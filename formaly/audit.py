"""Doubts a finished proof. "Proved" only means "matches the contract", so: how much does the contract say?

- complete:  proved that every input has exactly one acceptable answer. No wrong program can pass.
- gap:       a concrete wrong-looking answer the contract would also have accepted.
- survivor:  a broken version of this very function that Formaly would have proved too.
- unneeded:  preconditions the proof goes through without.
- dead:      lines no valid input can reach, so the proof says nothing about them.
Every gap and survivor is confirmed by running it, not just claimed by the solver."""
import ast
import copy
import dataclasses
import itertools
import random
import time
from dataclasses import dataclass, field

import z3

from . import solver
from .language import Module, Unsupported, infer_effects, is_call, parse_function
from .runtime import Runtime, generate
from .symbolic import Executor, ListV, State, equal, make

BUDGET = 25.0       # seconds per function


@dataclass
class Gap:
    args: list
    actual: object
    accepted: object
    note: str = ""


@dataclass
class Survivor:
    line: int
    original: str
    mutated: str
    args: list
    expected: object
    got: object


@dataclass
class Audit:
    complete: bool = False
    gap: Gap = None
    survivor: Survivor = None
    unneeded: list = field(default_factory=list)
    dead: list = field(default_factory=list)        # lines that no valid input can reach
    no_promise: bool = False
    acknowledged: str = None


def audit(ctx, f, result):
    out, start = Audit(acknowledged=f.loose), time.time()
    pool = ctx.pools.get(f.name) or []
    proof = result.proof
    out.dead = [line for line, ways in sorted(proof.arrivals.items())
                if all(solver.prove(facts, z3.BoolVal(False), proof.uses, 800, 2)[0] == "proved" for facts in ways)]
    try:
        out.unneeded = unneeded(ctx, f, start)
    except (Unsupported, z3.Z3Exception):
        pass
    if not f.ensures:
        out.no_promise = True
        return out
    if f.ret == "none" and not f.mutates:           # nothing comes out, so there is nothing to pin down
        return out
    try:
        out.gap = nearby_gap(ctx, f, pool)
        if out.gap is None:
            out.complete = complete(ctx, f)
        if out.gap is None and not out.complete:
            out.gap = solved_gap(ctx, f, pool, start)
    except (Unsupported, z3.Z3Exception):
        pass
    if not out.complete:
        out.survivor = survivor(ctx, f, pool, start)
    return out


# ---------------------------------------------------------------- is the answer pinned down?

def outcome(f, result, finals):
    """Everything a caller can observe, in a form that reads well."""
    lists = {p: a for (p, _), a in zip(f.params, finals) if p in f.mutates}
    if not lists:
        return result
    if f.ret == "none" and len(lists) == 1:
        return next(iter(lists.values()))
    return {**({"result": result} if f.ret != "none" else {}), **lists}


def variants(v, resize=True):
    """Slightly wrong versions of a value."""
    if type(v) is bool:
        return [not v]
    if type(v) is int:
        return [x for x in (v + 1, v - 1, 0, -v, v + 10) if x != v]
    if isinstance(v, tuple):
        return [v[:i] + (x,) + v[i + 1:] for i, a in enumerate(v) for x in variants(a)]
    if isinstance(v, list):
        out = [v[:i] + [x] + v[i + 1:] for i, a in enumerate(v[:3]) for x in variants(a)[:3]]
        out += [v[::-1], sorted(v)]
        if v:
            out.append([v[0]] * len(v))
        if resize:
            out += [[], v[:-1], v[1:], v + v[-1:], v + [0]]
        return [x for x in out if x != v]
    return []


def illustrative(pool):
    """Inputs big enough to be convincing and small enough to read."""
    def awkward(args):
        lens = [len(a) for a in args if isinstance(a, list)]
        nums = [int(x) for a in args for x in (a if isinstance(a, list) else [a])]
        dull = sum(3 * (n == 0) + 2 * (n < 0) + (abs(n) == 1) + (abs(n) > 20) for n in nums)
        repeats = 2 * (len(nums) - len(set(nums)))
        tidy = sum(a == sorted(a) for a in args if isinstance(a, list))
        return sum(abs(n - 3) for n in lens), dull + repeats + 3 * tidy, sum(map(abs, nums))
    return sorted(pool, key=awkward)


def nearby_gap(ctx, f, pool):
    rt = ctx.runtime
    for args in illustrative(pool)[:80]:
        status, result, finals, _ = rt.run(f, args)
        if status != "ok":
            continue
        tries = [(r, finals) for r in variants(result)]
        for i, (p, _) in enumerate(f.params):
            if p in f.mutates:
                tries += [(result, finals[:i] + [v] + finals[i + 1:]) for v in variants(finals[i], p in f.resizes)]
        for r, after in tries:
            if rt.accepts(f, args, r, after):
                return Gap(args, outcome(f, result, finals), outcome(f, r, after))
    return None


def after_state(ex, f, st, tag):
    """An arbitrary outcome the contract accepts, starting from st. Returns (outputs, constraints)."""
    env, facts, outputs = {}, [], []
    for p, t in f.params:
        env[p] = st.old[p]
        if p in f.mutates:
            env[p], more = make(t, f"{p}@{tag}")
            facts += more
            if p not in f.resizes:
                facts.append(env[p].len == st.old[p].len)
            outputs.append(env[p])
    if f.ret != "none":
        env["result"], more = make(f.ret, f"result@{tag}")
        facts += more
        outputs.append(env["result"])
    else:
        env["result"] = None
    s = State(env, st.old, st.pc)
    before = len(s.pc)
    facts += [ex.truth(ex.contract(c.expr, s, "ignore")) for c in f.ensures]
    return outputs, facts + [x.expr for x in s.pc[before:]]


def complete(ctx, f):
    """Prove that two outcomes accepted for the same input are always equal."""
    ex = Executor(ctx.theory, f)
    st = ex.start()
    (a, fa), (b, fb) = after_state(ex, f, st, "1"), after_state(ex, f, st, "2")
    for e in fa + fb:
        st.assume(e)
    return all(solver.prove(st.pc, equal(x, y), ex.uses, 3000)[0] == "proved" for x, y in zip(a, b))


def solved_gap(ctx, f, pool, start):
    """Fix a small input and ask the solver for a second acceptable answer."""
    from .prover import concrete, same
    ex = Executor(ctx.theory, f)
    st = ex.start()
    outs, facts = after_state(ex, f, st, "x")
    lens = [o.len for o in outs if isinstance(o, ListV)]
    for args in illustrative(pool)[:6]:
        if time.time() - start > BUDGET / 2:
            return None
        status, result, finals, _ = ctx.runtime.run(f, args)
        if status != "ok":
            continue
        actual = [a for (p, _), a in zip(f.params, finals) if p in f.mutates]
        actual += [result] if f.ret != "none" else []
        fixed = [same(st.old[p], a) for (p, _), a in zip(f.params, args)]
        differs = z3.Not(z3.And([match(o, a) for o, a in zip(outs, actual)]))
        answer, model = solver.satisfiable([x.expr for x in st.pc] + facts + fixed + [differs] +
                                           [n <= 6 for n in lens], ex.uses, 800)
        if answer != "yes":
            continue
        try:
            found = [concrete(model, o) for o in outs]
        except (ValueError, AttributeError):
            continue
        after = list(finals)
        for (i, (p, _)) in enumerate(f.params):
            if p in f.mutates:
                after[i] = found.pop(0)
        r = found.pop(0) if found else None
        if ctx.runtime.accepts(f, args, r, after) and (r, after) != (result, finals):
            return Gap(args, outcome(f, result, finals), outcome(f, r, after))
    return None


def match(v, value):
    from .prover import same
    return z3.And([match(x, y) for x, y in zip(v.items, value)]) if isinstance(value, tuple) else same(v, value)


# ---------------------------------------------------------------- broken versions

SWAPS = {ast.Lt: [ast.LtE], ast.LtE: [ast.Lt], ast.Gt: [ast.GtE, ast.Lt], ast.GtE: [ast.Gt],
         ast.Eq: [ast.NotEq], ast.NotEq: [ast.Eq], ast.Add: [ast.Sub], ast.Sub: [ast.Add],
         ast.Mult: [ast.Add], ast.FloorDiv: [ast.Mult], ast.Mod: [ast.FloorDiv], ast.And: [ast.Or], ast.Or: [ast.And]}


def edits(n):
    """Ways to break one syntax node, as functions that modify a copy of it."""
    def setter(attr, value):
        return lambda m: setattr(m, attr, value)
    if isinstance(n, ast.Compare):
        for i, op in enumerate(n.ops):
            for new in SWAPS.get(type(op), []):
                yield lambda m, i=i, new=new: m.ops.__setitem__(i, new())
    elif isinstance(n, (ast.BinOp, ast.AugAssign, ast.BoolOp)):
        for new in SWAPS.get(type(n.op), []):
            yield setter("op", new())
    elif isinstance(n, ast.Constant) and type(n.value) is int:
        yield setter("value", n.value + 1)
        yield setter("value", n.value - 1)
    elif isinstance(n, ast.Constant) and type(n.value) is bool:
        yield setter("value", not n.value)
    elif isinstance(n, ast.Call) and isinstance(n.func, ast.Name) and n.func.id in ("min", "max"):
        yield lambda m, new={"min": "max", "max": "min"}[n.func.id]: setattr(m.func, "id", new)


def mutants(f):
    """(description, line, function definition) for each single small change to the body."""
    def nodes(root):
        todo = list(root.body)
        while todo:
            n = todo.pop(0)
            if is_call(n, "invariant") or is_call(n, "decreases"):
                continue
            yield n
            todo += [c for c in ast.iter_child_nodes(n)]
    for i, n in enumerate(nodes(f.node)):
        for change in edits(n):
            fresh = copy.deepcopy(f.node)
            change(next(itertools.islice(nodes(fresh), i, None)))
            yield f"line {n.lineno}, edit {i}", n.lineno, ast.fix_missing_locations(fresh)
        if isinstance(n, (ast.Assign, ast.AugAssign)) or isinstance(n, ast.Expr) and isinstance(n.value, ast.Call):
            fresh = copy.deepcopy(f.node)
            m = next(itertools.islice(nodes(fresh), i, None))
            for parent in ast.walk(fresh):
                for name in ("body", "orelse"):
                    block = getattr(parent, name, None)
                    if isinstance(block, list) and m in block:
                        block[block.index(m)] = ast.copy_location(ast.Pass(), m)
            yield f"line {n.lineno}, without '{ast.unparse(n)}'", n.lineno, ast.fix_missing_locations(fresh)


def with_function(ctx, g):
    """The same module and proofs, but with one function replaced."""
    from .prover import Context
    functions = {**{n: copy.copy(x) for n, x in ctx.module.functions.items()}, g.name: g}
    infer_effects(functions)
    module = Module(functions, ctx.module.constants, ctx.module.skipped, ctx.module.rejected, ctx.module.path)
    new = Context(module, dataclasses.replace(ctx.options, timeout=min(ctx.options.timeout, 1.5),
                                              second_opinion=False, pool=60, hunt=False))
    new.verdicts = dict(ctx.verdicts)
    new.theory.symbols = {n: s for n, s in ctx.theory.symbols.items() if n != g.name}
    return new


def survivor(ctx, f, pool, start):
    from .prover import PROVED, verify
    baseline = []
    for args in illustrative(pool):
        status, result, finals, _ = ctx.runtime.run(f, args)
        if status == "ok":
            baseline.append((args, outcome(f, result, finals)))
    for _, line, node in mutants(f):
        if time.time() - start > BUDGET:
            return None
        try:
            g = parse_function(node)
            new = with_function(ctx, g)
            differs, caught = None, False
            for args, expected in baseline:
                status, result, finals, _ = new.runtime.run(g, args, fuel=4000)
                if status != "ok":
                    caught = True
                    break
                if differs is None and outcome(g, result, finals) != expected:
                    differs = (args, expected, outcome(g, result, finals))
            if caught or differs is None or verify(new, g).verdict != PROVED:
                continue
        except (Unsupported, z3.Z3Exception):
            continue
        before, after = shown(f.node, line), shown(node, line)
        return Survivor(line, before, after, *differs)
    return None


def shown(node, line):
    """The statement at a line, header only."""
    for n in ast.walk(node):
        if isinstance(n, ast.stmt) and n.lineno == line and n is not node:
            return ast.unparse(n).splitlines()[0]
    return ""


# ---------------------------------------------------------------- preconditions

def unneeded(ctx, f, start):
    from .prover import PROVED, verify
    out = []
    for i, c in enumerate(f.requires):
        if time.time() - start > BUDGET / 2:
            break
        g = copy.copy(f)
        g.requires = f.requires[:i] + f.requires[i + 1:]
        new = with_function(ctx, g)
        g = new.module.functions[g.name]
        needed = False
        for args in itertools.islice(generate(g, random.Random(f.name)), 500):
            status, *_ = new.runtime.run(g, args, fuel=4000)
            if status in ("violation", "fuel"):
                needed = True
                break
        if not needed and verify(new, g).verdict == PROVED:
            out.append(c.text)
    return out
