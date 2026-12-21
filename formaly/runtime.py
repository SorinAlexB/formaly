"""Runs the user's functions in real CPython with every contract switched on.

A bug is only ever reported after it has happened here, so a counterexample is never a solver artefact.
Only functions with contracts are executed, never the rest of the module."""
import ast
import copy
import itertools
import random
import sys

from .language import bind_args

FUEL = 20_000
_const = lambda v: ast.Constant(v)


class Violation(Exception):
    def __init__(self, kind, line, what):
        super().__init__(what)
        self.kind, self.line, self.what = kind, line, what


class InvalidInput(Exception):
    pass


class OutOfFuel(Exception):
    pass


def size(args):
    return sum(sum(1 + abs(int(x)) for x in a) + 1 if isinstance(a, list) else abs(int(a)) for a in args)


class Rewrite(ast.NodeTransformer):
    """Adds checks to code and contracts. Line numbers are preserved, so tracebacks stay meaningful."""

    def __init__(self, rt, f=None, params=()):
        self.rt, self.f, self.params, self.n = rt, f, params, itertools.count()
        self.bound = []

    def support(self, name, node, *args):
        return ast.copy_location(ast.Call(ast.Attribute(ast.Name("__s", ast.Load()), name, ast.Load()),
                                          list(args), []), node)

    # ---- expressions
    def visit_Subscript(self, n):
        self.generic_visit(n)
        if isinstance(n.slice, ast.Slice):
            return n
        literal = isinstance(n.slice, ast.Constant) or (
            isinstance(n.slice, ast.UnaryOp) and isinstance(n.slice.operand, ast.Constant))
        text = ast.unparse(n)
        if isinstance(n.ctx, ast.Load):
            return self.support("get", n, n.value, n.slice, _const(literal), _const(n.lineno), _const(text))
        n.slice = self.support("index", n, n.value, n.slice, _const(literal), _const(n.lineno), _const(text))
        return n

    def comprehension(self, n):
        names = {t.id for g in n.generators for t in ast.walk(g.target) if isinstance(t, ast.Name)}
        self.bound.append(names)
        self.generic_visit(n)
        self.bound.pop()
        return n
    visit_GeneratorExp = visit_ListComp = comprehension

    def visit_Call(self, n):
        if isinstance(n.func, ast.Name):
            if n.func.id == "implies" and len(n.args) == 2:
                a, b = (self.visit(x) for x in n.args)
                return ast.copy_location(ast.BoolOp(ast.Or(), [ast.UnaryOp(ast.Not(), a), b]), n)
            if n.func.id == "old" and len(n.args) == 1:
                hidden = set().union(*self.bound) if self.bound else set()
                inner = copy.deepcopy(n.args[0])
                for x in ast.walk(inner):
                    if isinstance(x, ast.Name) and x.id in self.params and x.id not in hidden:
                        x.id = "__old_" + x.id
                return self.visit(inner)
            if n.func.id == "pos" and len(n.args) == 1 and isinstance(n.args[0], ast.Name):
                return ast.copy_location(ast.Name("__pos_" + n.args[0].id, ast.Load()), n)
            if n.func.id in self.rt.module.functions:
                g = self.rt.module.functions[n.func.id]
                args = [self.visit(a) for a in bind_args(g, n)]
                return self.support("call", n, _const(g.name), _const(n.lineno), *args)
        self.generic_visit(n)
        return n

    # ---- statements
    def stmts(self, body):
        out = []
        for s in body:
            r = self.visit(s)
            out += r if isinstance(r, list) else [r]
        return out

    def visit_If(self, n):
        n.test, n.body, n.orelse = self.visit(n.test), self.stmts(n.body), self.stmts(n.orelse)
        return n

    def head(self, n, key, extra):
        env = ast.Call(ast.Name("__locals", ast.Load()), [], [])
        extra = ast.Dict([_const(k) for k in extra], [ast.Name(v, ast.Load()) for v in extra.values()])
        return ast.Expr(self.support("head", n, _const(key), env, extra))

    def visit_While(self, n):
        spec = self.f.loop_of(n)
        stop = ast.If(ast.UnaryOp(ast.Not(), self.visit(n.test)), [ast.Break()], [])
        loop = ast.While(_const(True), [self.head(n, spec.key, {}), stop] + self.stmts(copy.deepcopy(spec.body)), [])
        return [ast.Expr(self.support("enter", n, _const(spec.key))), loop]

    def visit_For(self, n):
        spec, u = self.f.loop_of(n), next(self.n)
        k, hi, seq = f"__k{u}", f"__hi{u}", f"__seq{u}"
        name = lambda x, ctx=None: ast.Name(x, ctx or ast.Load())
        let = lambda x, v: ast.Assign([name(x, ast.Store())], v)
        it, step, pre, bind, head = n.iter, 1, [], [], {}
        fn = it.func.id if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) else None
        if fn == "range":
            a = [self.visit(x) for x in it.args]
            if len(a) == 3:
                step = ast.literal_eval(it.args[2])
            pre = [let(k, a[0] if len(a) > 1 else _const(0)), let(hi, a[1] if len(a) > 1 else a[0])]
            bind, head = [let(n.target.id, name(k))], {n.target.id: k}
        else:
            index, elem = (n.target.elts[0].id, n.target.elts[1].id) if fn == "enumerate" else (None, n.target.id)
            pre = [let(seq, self.visit(it.args[0] if fn == "enumerate" else it)), let(k, _const(0)),
                   let(hi, ast.Call(name("len"), [name(seq)], []))]
            bind = [let(elem, ast.Subscript(name(seq), name(k), ast.Load())), let("__pos_" + elem, name(k))]
            head = {"__pos_" + elem: k}
            if index:
                bind.append(let(index, name(k)))
                head[index] = k
        done = ast.Compare(name(k), [ast.GtE() if step > 0 else ast.LtE()], [name(hi)])
        body = [self.head(n, spec.key, head), ast.If(done, [ast.Break()], [])] + bind + \
               [let(k, ast.BinOp(name(k), ast.Add(), _const(step)))] + self.stmts(copy.deepcopy(spec.body))
        return pre + [ast.Expr(self.support("enter", n, _const(spec.key))), ast.While(_const(True), body, [])]


class Runtime:
    def __init__(self, module):
        self.module, self.code, self.frames, self.fuel, self.probe = module, {}, [], 0, None
        self.specs = {}
        self.ns = {"__s": self, "__locals": locals, "permutation": lambda a, b: sorted(a) == sorted(b),
                   **module.constants}
        self.top_requires = True

    # ---- compiling
    def compile_spec(self, expr, f):
        key = id(expr)
        if key not in self.specs:
            tree = ast.Expression(Rewrite(self, f, set(f.types)).visit(copy.deepcopy(expr)))
            self.specs[key] = (compile(ast.fix_missing_locations(tree), self.module.path, "eval"), expr)
        return self.specs[key][0]

    def function(self, f):
        if f.name not in self.code:
            rw = Rewrite(self, f, set(f.types))
            body = rw.stmts(copy.deepcopy(f.body))
            args = ast.arguments([], [ast.arg(p) for p, _ in f.params], None, [], [], None, [])
            d = ast.FunctionDef(f.name, args, body or [ast.Pass()], [], None, None, lineno=f.line, col_offset=0,
                                end_lineno=f.node.end_lineno, end_col_offset=0)
            if hasattr(d, "type_params"):
                d.type_params = []
            tree = ast.fix_missing_locations(ast.Module([d], []))
            ns = dict(self.ns)
            exec(compile(tree, self.module.path, "exec", optimize=0), ns)
            self.code[f.name] = ns[f.name]
        return self.code[f.name]

    # ---- hooks called by instrumented code
    def tick(self, n=1):
        self.fuel -= n
        if self.fuel < 0:
            raise OutOfFuel()

    def index(self, xs, i, literal, line, text):
        if isinstance(xs, tuple):
            return i
        if i >= len(xs) or i < -len(xs):
            raise Violation("crash", line, f"IndexError: {text} with index {i}, length {len(xs)}")
        if i < 0 and not literal:
            raise Violation("crash", line, f"{text} uses negative index {i}, which Python silently wraps to the end")
        return i

    def get(self, xs, i, literal, line, text):
        return xs[self.index(xs, i, literal, line, text)]

    def enter(self, key):
        if self.probe and self.frames[-1][0] is self.target:
            self.probe("enter", key, None)

    def head(self, key, env, extra):
        self.tick()
        f, old = self.frames[-1]
        env = {**env, **extra}
        spec = f.loops[key]
        for c in spec.invariants:
            if not self.evaluate(c, f, env, old):
                raise Violation("invariant", c.line, f"the invariant is false: {c.text}")
        if self.probe and f is self.target:
            self.probe("head", key, {**self.ns, **env, **old})

    def evaluate(self, clause, f, env, old):
        try:
            return bool(eval(self.compile_spec(clause.expr, f), {**self.ns, **env, **old}))
        except Violation as v:
            raise Violation("contract", clause.line, f"the contract itself fails to evaluate: {clause.text} ({v.what})")
        except (ZeroDivisionError, IndexError, NameError, TypeError) as e:
            raise Violation("contract", clause.line, f"the contract itself fails to evaluate: {clause.text} ({e})")

    def call(self, name, line, *args):
        self.tick()
        if len(self.frames) > 150:
            raise OutOfFuel()
        f = self.module.functions[name]
        nested = bool(self.frames)
        env = dict(zip((p for p, _ in f.params), args))
        old = {"__old_" + p: (list(v) if isinstance(v, list) else v) for p, v in env.items()}
        for c in f.requires:
            if (nested or self.top_requires) and not self.evaluate(c, f, env, old):
                if not nested:
                    raise InvalidInput()
                raise Violation("precondition", line, f"calls {name}({', '.join(map(repr, args))}) but it needs {c.text}")
        compiled = self.function(f)         # outside the try: a fault in Formaly must not look like a user bug
        self.frames.append((f, old))
        try:
            result = compiled(*args)
        except (Violation, OutOfFuel, InvalidInput, RecursionError, MemoryError):
            raise
        except Exception as e:
            tb, at = e.__traceback__, None
            while tb:
                if tb.tb_frame.f_code.co_filename == self.module.path:
                    at = tb.tb_lineno
                tb = tb.tb_next
            raise Violation("crash", at or f.line, f"{type(e).__name__}: {e}".rstrip(": "))
        finally:
            self.frames.pop()
        if result is None and f.ret != "none":
            raise Violation("crash", f.line, "reaches the end without returning a value")
        for c in f.ensures:
            if not self.evaluate(c, f, {**env, "result": result}, old):
                got = f"returned {result!r}" if f.ret != "none" else \
                    "left " + ", ".join(f"{p} = {env[p]!r}" for p in sorted(f.mutates)) if f.mutates else "finished"
                raise Violation("postcondition", c.line, f"{got}, breaking the promise: {c.text}")
        return result

    # ---- entry points
    def run(self, f, args, fuel=FUEL, probe=None, requires=True):
        """(status, result, final args, violation) with status ok / invalid / violation / fuel"""
        args = copy.deepcopy(list(args))
        self.frames, self.fuel, self.probe, self.target, self.top_requires = [], fuel, probe, f, requires
        limit = sys.getrecursionlimit()
        sys.setrecursionlimit(max(limit, 5000))
        try:
            return "ok", self.call(f.name, f.line, *args), args, None
        except InvalidInput:
            return "invalid", None, args, None
        except Violation as v:
            return "violation", None, args, v
        except (OutOfFuel, RecursionError, MemoryError):
            return "fuel", None, args, None
        finally:
            sys.setrecursionlimit(limit)
            self.probe = None

    def valid(self, f, args):
        """Does the precondition hold? A precondition that crashes counts as reaching the function."""
        self.frames, self.fuel = [], FUEL
        env = dict(zip((p for p, _ in f.params), args))
        old = {"__old_" + p: v for p, v in env.items()}
        try:
            return all(self.evaluate(c, f, env, old) for c in f.requires)
        except Violation:
            return True
        except (OutOfFuel, RecursionError):
            return False

    def accepts(self, f, before, result, after):
        """Would the contract be satisfied if the function had produced this?"""
        self.frames, self.fuel = [], FUEL
        env = {p: (a if isinstance(a, list) else b) for (p, _), b, a in zip(f.params, before, after)}
        old = {"__old_" + p: b for (p, _), b in zip(f.params, before)}
        try:
            return all(self.evaluate(c, f, {**env, "result": result}, old) for c in f.ensures)
        except (Violation, OutOfFuel, RecursionError):
            return False


# ---------------------------------------------------------------- inputs

def constants_in(f):
    out = {n.value for t in f.body + [c.expr for c in f.requires + f.ensures]
           for n in ast.walk(t) if isinstance(n, ast.Constant) and type(n.value) is int}
    return sorted(c for c in out if abs(c) < 10 ** 6)


def generate(f, rng, extra=()):
    """An endless stream of varied inputs, small ones first."""
    near = sorted({c + d for c in extra for d in (-1, 0, 1)}) or [0]
    small = list(range(-2, 4))
    domains = []
    for _, t in f.params:
        if t == "int":
            domains.append([0, 1, -1, 2, 3])
        elif t == "bool":
            domains.append([False, True])
        else:
            unit = [False, True] if t[1] == "bool" else [0, 1, 2]
            domains.append([[]] + [[a] for a in unit] + [[a, b] for a in unit for b in unit])
    yield from (list(map(copy.copy, c)) for c in itertools.islice(itertools.product(*domains), 400))
    while True:
        style, n, args = rng.randrange(6), rng.randrange(1, 7), []
        for _, t in f.params:
            if t == "int":
                args.append(rng.choice([rng.choice(small), rng.choice(near), rng.randrange(0, 7),
                                        rng.randrange(-40, 60), n - 1, n, rng.randrange(n)]))
            elif t == "bool":
                args.append(rng.random() < 0.5)
            else:
                m = n if rng.random() < 0.7 else rng.randrange(0, 7)
                if t[1] == "bool":
                    xs = [rng.random() < 0.5 for _ in range(m)]
                else:
                    wide = 4 if style < 3 else 30
                    xs = [rng.choice(near) if rng.random() < 0.1 else rng.randrange(-wide, wide + 1) for _ in range(m)]
                    if style in (1, 4):
                        xs.sort()
                    if style == 2:
                        xs = xs[:1] * m
                args.append(xs)
        yield args


def shrink(rt, f, args, violation, budget=600):
    """Find the smallest input that still goes wrong."""
    best, why = args, violation
    improved = True
    while improved and budget > 0:
        improved = False
        for cand in smaller(best):
            budget -= 1
            if budget <= 0:
                break
            if size(cand) < size(best):
                status, _, _, v = rt.run(f, cand)
                if status == "violation":
                    best, why, improved = cand, v, True
                    break
    return best, why


def smaller(args):
    for i, a in enumerate(args):
        def swap(x):
            return args[:i] + [x] + args[i + 1:]
        if isinstance(a, list):
            for n in (0, 1, 2, len(a) // 2):
                if n < len(a):
                    yield swap(a[:n])
            for j in range(len(a)):
                yield swap(a[:j] + a[j + 1:])
            for j, x in enumerate(a):
                if type(x) is int and x:
                    for y in {0, 1, x // 2, x - 1 if x > 0 else x + 1}:
                        yield swap(a[:j] + [y] + a[j + 1:])
        elif type(a) is int and a:
            for y in (0, 1, -1, a // 2, a - 1 if a > 0 else a + 1):
                yield swap(y)
        elif a is True:
            yield swap(False)
    # lower an index and shorten a list together
    ints = [i for i, a in enumerate(args) if type(a) is int and a > 0]
    lists = [i for i, a in enumerate(args) if isinstance(a, list) and a]
    for i in ints:
        for l in lists:
            for cut in (args[l][1:], args[l][:-1]):
                c = list(args)
                c[i], c[l] = args[i] - 1, cut
                yield c
