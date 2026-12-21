"""Guesses loop invariants, so that most loops need no annotation.

1. Guess: turn the postcondition into a statement about the part already processed
   ("best >= every x in xs"  ->  "best >= every x in xs[:i]"), compare variables with each other, and solve for
   equations satisfied by the numbers seen at run time ("total + a * n == old(a) * old(n)").
2. Test: run the function and throw away every guess that is ever false.
3. Prove: the prover keeps only guesses that are provably preserved by the loop.
Guessing can therefore never make a proof wrong; at worst it does not help."""
import ast
import copy
import itertools
import math
from fractions import Fraction

from .language import effects
from .runtime import OutOfFuel, Violation

LIMIT = 48


def parse(text):
    return ast.parse(text, mode="eval").body


def key(e):
    return ast.unparse(e)


class Replace(ast.NodeTransformer):
    """Replace sub-expressions by text; optionally only the n-th occurrence."""

    def __init__(self, table, only=None):
        self.table, self.only, self.seen = table, only, -1

    def visit(self, n):
        if isinstance(n, ast.expr) and key(n) in self.table:
            self.seen += 1
            if self.only is None or self.seen == self.only:
                return copy.deepcopy(self.table[key(n)])
            return n
        return self.generic_visit(n)


def swap(e, table, only=None):
    return Replace(table, only).visit(copy.deepcopy(e))


class Simplify(ast.NodeTransformer):
    def visit_Subscript(self, n):
        self.generic_visit(n)
        if isinstance(n.value, ast.Tuple) and isinstance(n.slice, ast.Constant) and type(n.slice.value) is int:
            return n.value.elts[n.slice.value]
        return n

    def visit_UnaryOp(self, n):
        self.generic_visit(n)
        if isinstance(n.op, ast.Not) and isinstance(n.operand, ast.Constant):
            return ast.Constant(not n.operand.value)
        return n

    def visit_Compare(self, n):
        self.generic_visit(n)
        if len(n.ops) == 1 and isinstance(n.ops[0], (ast.Eq, ast.NotEq)):
            a, b, eq = n.left, n.comparators[0], isinstance(n.ops[0], ast.Eq)
            lit = lambda x: ast.literal_eval(x) if isinstance(x, (ast.Constant, ast.UnaryOp)) and not any(
                isinstance(y, ast.Name) for y in ast.walk(x)) and not isinstance(getattr(x, "op", None), ast.Not) else None
            va, vb = lit(a), lit(b)
            if va is not None and vb is not None and type(va) is type(vb):
                return ast.Constant((va == vb) == eq)
            for v, other in ((va, b), (vb, a)):
                if type(v) is bool:
                    return other if v == eq else ast.UnaryOp(ast.Not(), other)
        return n

    def visit_BoolOp(self, n):
        self.generic_visit(n)
        both = isinstance(n.op, ast.And)
        vals = [v for v in n.values if not (isinstance(v, ast.Constant) and v.value is both)]
        if any(isinstance(v, ast.Constant) and v.value is (not both) for v in vals):
            return ast.Constant(not both)
        return ast.Constant(both) if not vals else vals[0] if len(vals) == 1 else ast.BoolOp(n.op, vals)

    def visit_Call(self, n):
        self.generic_visit(n)
        if isinstance(n.func, ast.Name) and n.func.id == "implies" and len(n.args) == 2 \
                and isinstance(n.args[0], ast.Constant):
            return n.args[1] if n.args[0].value else ast.Constant(True)
        return n


def conjuncts(e):
    if isinstance(e, ast.BoolOp) and isinstance(e.op, ast.And):
        return [c for v in e.values for c in conjuncts(v)]
    if isinstance(e, ast.Compare) and len(e.ops) > 1:
        sides = [e.left] + e.comparators
        return [ast.Compare(a, [op], [b]) for a, op, b in zip(sides, e.ops, sides[1:])]
    if isinstance(e, ast.Constant):
        return []
    return [e]


def rename_bound(e, taken):
    """Give quantified variables names that cannot collide with the function's locals."""
    names = [t.id for n in ast.walk(e) if isinstance(n, ast.comprehension)
             for t in ast.walk(n.target) if isinstance(t, ast.Name)]
    table, fresh = {}, (n for n in itertools.chain("kjmpqrst", (f"k{i}" for i in itertools.count())) if n not in taken)
    e = copy.deepcopy(e)
    for n in names:
        table.setdefault(n, next(fresh))
    for n in ast.walk(e):
        if isinstance(n, ast.Name) and n.id in table:
            n.id = table[n.id]
    return e, set(table.values())


def fix_first(e, name):
    """'for all p, for all q: ...' -> 'for all q: ...' with p fixed: what an inner loop is working on."""
    out = []
    for i, n in enumerate(ast.walk(e)):
        if isinstance(n, ast.GeneratorExp) and len(n.generators) > 1 and isinstance(n.generators[0].target, ast.Name):
            fresh = copy.deepcopy(e)
            g = next(itertools.islice(ast.walk(fresh), i, None))
            var = g.generators.pop(0).target.id
            for x in ast.walk(g):
                if isinstance(x, ast.Name) and x.id == var:
                    x.id = name
            out.append(fresh)
    return out


def numbers(f, head):
    """The integer quantities at a loop head, and whether the loop changes them. Input to `equations`."""
    types, changed = head
    out = {n: n in changed for n, t in types.items() if t == "int" and ":" not in n}
    out.update({f"pos({n[4:]})": True for n in types if n.startswith("pos:")})
    out.update({f"len({n})": n in changed for n, t in types.items() if isinstance(t, tuple) and t[0] == "list"})
    out.update({f"old({p})": False for p, t in f.params if t == "int" and p in changed})
    return dict(list(out.items())[:12])


def equations(moving, rows):
    """Equations that hold in every row: first linear ones, then ones with products of two quantities.
    moving: name -> does the loop change it. Exact arithmetic, so nothing is 'nearly' true."""
    given = list(moving)
    names = sorted(given, key=lambda n: (moving[n], n))              # explain moving parts by fixed ones
    rows = [[Fraction(r[given.index(n)]) for n in names] for r in rows]
    if len(rows) < len(names) + 4:
        return []
    columns = [("1", False, [Fraction(1)] * len(rows))]
    columns += [(n, moving[n], [r[i] for r in rows]) for i, n in enumerate(names)]
    linear, redundant = null_space(columns)
    basic = [c for c in columns[1:] if c[0] not in redundant]        # the rest follow from the linear equations
    products = [(f"{a} * {b}", ma or mb, [x * y for x, y in zip(u, v)])
                for (a, ma, u), (b, mb, v) in itertools.combinations_with_replacement(basic, 2)]
    if len(basic) > 8 or len(rows) < len(basic) + len(products) + 8:
        return linear
    return linear + null_space([columns[0]] + basic + products)[0]


def null_space(columns):
    """Every way to write one column as a combination of earlier ones: (equations as text, names of those columns)."""
    terms, moves, data = zip(*columns)
    m, pivots, at = [list(r) for r in zip(*data)], [], 0
    for col in range(len(terms)):                                    # Gauss-Jordan elimination
        row = next((i for i in range(at, len(m)) if m[i][col]), None)
        if row is None:
            continue
        m[at], m[row] = m[row], m[at]
        lead = m[at][col]
        m[at] = [x / lead for x in m[at]]
        for i in range(len(m)):
            if i != at and m[i][col]:
                k = m[i][col]
                m[i] = [x - k * y for x, y in zip(m[i], m[at])]
        pivots.append(col)
        at += 1
    out, free = [], [c for c in range(len(terms)) if c not in pivots]
    for f in free:
        coef = {f: Fraction(-1), **{p: m[i][f] for i, p in enumerate(pivots) if m[i][f]}}
        scale = math.lcm(*(c.denominator for c in coef.values()))
        whole = {t: int(c * scale) for t, c in coef.items()}
        if len(whole) > 6 or max(map(abs, whole.values())) > 24 or not any(moves[t] for t in whole):
            continue                                                 # too contrived, or nothing to do with the loop

        def side(sign):
            parts = [(abs(c), terms[t]) for t, c in sorted(whole.items()) if c * sign > 0]
            return " + ".join(str(c) if t == "1" else t if c == 1 else f"{c} * {t}" for c, t in parts) or "0"
        out.append(f"{side(-1)} == {side(1)}")
    return out, {terms[f] for f in free}


def free_terms(e, bound, types):
    """Whole integer quantities in e that a loop might be 'on its way to': n, len(xs), len(xs) - 1, ..."""
    out = []

    def visit(n, parent_ok):
        if isinstance(n, ast.expr):
            names = {x.id for x in ast.walk(n) if isinstance(x, ast.Name)}
            simple = isinstance(n, ast.Name) and types.get(n.id) == "int" or \
                isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("len", "old") or \
                isinstance(n, ast.BinOp) and isinstance(n.op, (ast.Add, ast.Sub))
            if simple and not names & bound and names and key(n) not in {key(o) for o in out}:
                out.append(n)
        for c in ast.iter_child_nodes(n):
            visit(c, True)
    visit(e, True)
    return out


def guesses(f, module, spec, head, loop_constants=()):
    """Candidate invariants for one loop, as {text: expr}. `head` = (types of variables there, names it changes)."""
    types, changed = head
    out = {}

    def offer(e):
        for c in conjuncts(Simplify().visit(copy.deepcopy(e))):
            c = ast.fix_missing_locations(c)
            out.setdefault(key(c), c)

    counters = []
    for n, t in types.items():
        if n in changed and t == "int":
            counters.append(f"pos({n[4:]})" if n.startswith("pos:") else n)
    grown = [f"len({n})" for n, t in types.items() if n in changed and isinstance(t, tuple) and t[0] == "list"]
    rebound, written, _ = effects(f.body, module.functions)
    entry = {p: parse(f"old({p})") for p, t in f.params if t != "none" and p in rebound | written and not
             isinstance(t, tuple)}

    # --- 1. the postcondition, partially achieved
    returns = {key(n.value): n.value for t in f.body for n in ast.walk(t) if isinstance(n, ast.Return) and n.value}
    results = list(returns.values()) or [None]
    taken = set(types) | set(f.types) | {n.id for t in f.body for n in ast.walk(t) if isinstance(n, ast.Name)}
    lists = {n for n, t in types.items() if isinstance(t, tuple) and t[0] == "list"}
    for c in f.ensures:
        base, bound = rename_bound(c.expr, taken)
        base = swap(base, {p: e for p, e in entry.items()}) if entry else base
        for r in results:
            if r is not None and not {x.id for x in ast.walk(r) if isinstance(x, ast.Name)} <= \
                    set(types) | {"len", "old"} | set(module.functions):
                continue
            goal = swap(base, {"result": r}) if r is not None else base
            parts = conjuncts(Simplify().visit(goal))
            ints = [n for n, t in types.items() if t == "int" and ":" not in n]
            for part in parts + [q for p in parts for v in ints for q in fix_first(p, v)]:
                offer(part)
                for term in free_terms(part, bound, {**types, **f.types}):
                    count = sum(key(x) == key(term) for x in ast.walk(part) if isinstance(x, ast.expr))
                    for v in counters + grown:
                        if v == key(term):
                            continue
                        for target in (v, f"{v} + 1", f"{v} - 1"):
                            offer(swap(part, {key(term): parse(target)}))
                            if count > 1:
                                for i in range(min(count, 3)):
                                    offer(swap(part, {key(term): parse(target)}, only=i))
                for l in lists:                       # "for all x in xs" -> "for all x in xs[:i]"
                    whole = [f"old({l})", l]
                    for w in whole:
                        count = sum(key(x) == w for x in ast.walk(part) if isinstance(x, ast.expr))
                        for v in counters:
                            piece = parse(f"{w}[:{v}]")
                            for i in range(min(count, 3)):
                                offer(swap(part, {w: piece}, only=i))
                            if count > 1:
                                offer(swap(part, {w: piece}))

    # --- 2. parts of a list the loop has not touched yet
    for n in lists & changed & set(f.types):
        for v in counters:
            offer(parse(f"all({n}[k_] == old({n})[k_] for k_ in range({v}, len({n})))"))
        offer(parse(f"len({n}) == len(old({n}))"))

    # --- 3. invariants the user wrote for neighbouring loops
    for other in f.loops.values():
        if other.key != spec.key:
            for c in other.invariants:
                offer(c.expr)

    # --- 4. comparisons between numbers in scope
    terms = [n for n, t in types.items() if t == "int" and not n.startswith("pos:")]
    terms += [f"len({n})" for n in sorted(lists)] + [f"old({p})" for p in entry if types.get(p) == "int"]
    terms += [c for c in counters if c.startswith("pos(")] + ["0", "1"]
    for v in counters + grown:
        for t in terms:
            if v != t and not (t in counters + grown and t < v):
                for op in ("==", "<=", ">="):
                    offer(parse(f"{v} {op} {t}"))
                if t not in ("0", "1"):
                    offer(parse(f"{v} <= {t} + 1"))
                    offer(parse(f"{v} >= {t} - 1"))
                    offer(parse(f"{v} == {t} + 1"))
                    offer(parse(f"{v} == {t} - 1"))
    return out


def measures(spec, head):
    """Quantities that might count down to the end of a while loop."""
    types, changed = head
    test, out, gaps = spec.node.test, [], []
    for c in conjuncts(test):
        if isinstance(c, ast.Compare) and len(c.ops) == 1:
            a, b = key(c.left), key(c.comparators[0])
            if isinstance(c.ops[0], (ast.Lt, ast.LtE, ast.NotEq)):
                gaps.append(f"({b}) - ({a})")
            if isinstance(c.ops[0], (ast.Gt, ast.GtE, ast.NotEq)):
                gaps.append(f"({a}) - ({b})")
    out += gaps + [g + " + 1" for g in gaps]
    if len(gaps) > 1:
        out.append(" + ".join(gaps))
    ints = [n for n, t in types.items() if t == "int" and ":" not in n]
    lists = [n for n, t in types.items() if isinstance(t, tuple) and t[0] == "list"]
    out += [n for n in ints if n in changed] + [f"len({n})" for n in lists if n in changed]
    for b in ints + [f"len({n})" for n in lists]:
        for a in ints:
            if a != b and (a in changed or b in changed):
                out.append(f"{b} - {a}")
    moving = [n for n in ints if n in changed]
    if len(moving) == 2 and len(lists) >= 2:
        out += [f"len({x}) - {a} + len({y}) - {b}" for x in lists for y in lists if x != y
                for a, b in [moving]]
    seen, uniq = set(), []
    for t in out:
        e = parse(t)
        if key(e) not in seen:
            seen.add(key(e))
            uniq.append(e)
    return uniq


def survivors(rt, f, pool, table, meas, nums=None):
    """Step 2: run the function on every input, keeping only guesses that were never false."""
    nums = nums or {}
    counted = {k: [parse(n) for n in names] for k, names in nums.items()}
    rows = {k: {} for k in nums}
    live = {k: dict(g) for k, g in table.items()}
    live_m = {k: dict(enumerate(m)) for k, m in meas.items()}
    code, last, visits = {}, {}, {k: 0 for k in table}

    def compiled(e):
        if id(e) not in code:
            code[id(e)] = rt.compile_spec(e, f)
        return code[id(e)]

    def probe(event, k, env):
        if event == "enter":
            last.pop(k, None)
            return
        visits[k] = visits.get(k, 0) + 1
        if visits[k] > 1500:
            return
        if k in rows and len(rows[k]) < 150:
            try:
                row = tuple(eval(compiled(e), env) for e in counted[k])
                if max(map(abs, row), default=0) < 10 ** 9:
                    rows[k][row] = True
            except (Violation, OutOfFuel, Exception):
                pass
        for text, e in list(live.get(k, {}).items()):
            try:
                good = eval(compiled(e), env)
            except (Violation, OutOfFuel, Exception):
                good = False
            if not good:
                del live[k][text]
        if k in live_m:
            now = {}
            for i, e in list(live_m[k].items()):
                try:
                    now[i] = eval(compiled(e), env)
                except (Violation, OutOfFuel, Exception):
                    del live_m[k][i]
                    continue
                before = last.get(k, {}).get(i)
                if before is not None and not (now[i] < before and before >= 0):
                    del live_m[k][i]
            last[k] = now

    for args in pool:
        last.clear()
        rt.run(f, args, fuel=4000, probe=probe)
    for k, g in live.items():
        learned = {key(e): e for e in map(parse, equations(nums[k], list(rows[k])))} if k in nums else {}
        rest = sorted(strongest(g).items(), key=lambda kv: ("all(" not in kv[0], len(kv[0])))
        live[k] = {**learned, **dict(rest[:LIMIT])}
    return live, {k: list(m.values())[:6] for k, m in live_m.items()}


def strongest(g):
    """Drop 'v <= t + 1' when 'v <= t' also survived, and so on."""
    out = dict(g)
    for t in list(out):
        if t.endswith(" + 1") and " <= " in t and t[:-4] in g:
            del out[t]
        elif t.endswith(" - 1") and " >= " in t and t[:-4] in g:
            del out[t]
    return out
