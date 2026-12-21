"""Runs a function on unknown inputs, turning every way it could go wrong into a formula
("obligation"). If all obligations hold, the function meets its contract on every input."""
import ast
import itertools
from dataclasses import dataclass, field

import z3

from .language import BUILTINS, SPEC_ONLY, Unsupported, bind_args, effects, parse_type, pretty, show_type

MAX_PATHS = 600
_uid = itertools.count()


# ---------------------------------------------------------------- values
# ints and bools are plain z3 terms. Python's int is unbounded, and so is z3's: no overflow gap.

class ListV:
    """A list is a window [off, off+len) onto an infinite array. Slicing just moves the window."""
    __slots__ = ("arr", "off", "len", "elem")

    def __init__(self, arr, off, length, elem):
        self.arr, self.off, self.len, self.elem = arr, off, length, elem

    def at(self, i):
        return z3.Select(self.arr, add(self.off, i))

    def put(self, i, v):
        return ListV(z3.Store(self.arr, add(self.off, i), v), self.off, self.len, self.elem)

    def flat(self):
        return [self.arr, self.off, self.len]


class TupleV:
    __slots__ = ("items",)

    def __init__(self, items):
        self.items = list(items)


class NoneV:
    pass


NONE = NoneV()


def num(v):
    return v.as_long() if z3.is_int_value(v) else None


def add(a, b):
    if num(a) == 0:
        return b
    if num(b) == 0:
        return a
    return a + b


def sub(a, b):
    return a if num(b) == 0 else a - b


def is_int(v):
    return isinstance(v, z3.ExprRef) and v.sort() == z3.IntSort()


def is_bool(v):
    return isinstance(v, z3.ExprRef) and v.sort() == z3.BoolSort()


def type_of(v):
    if is_int(v):
        return "int"
    if is_bool(v):
        return "bool"
    if isinstance(v, ListV):
        return ("list", v.elem)
    if isinstance(v, TupleV):
        return ("tuple",) + tuple(type_of(i) for i in v.items)
    return "none"


def sort_of(t):
    return z3.IntSort() if t == "int" else z3.BoolSort()


def make(t, name):
    """A fresh unknown of type t, and the facts every value of that type satisfies."""
    if t in ("int", "bool"):
        return z3.Const(name, sort_of(t)), []
    if t == "none":
        return NONE, []
    if t[0] == "list":
        n = z3.Int(name + ".len")
        return ListV(z3.Array(name, z3.IntSort(), sort_of(t[1])), z3.IntVal(0), n, t[1]), [n >= 0]
    parts = [make(x, f"{name}.{i}") for i, x in enumerate(t[1:])]
    return TupleV([p[0] for p in parts]), [f for p in parts for f in p[1]]


def equal(a, b, node=None):
    if isinstance(a, ListV) and isinstance(b, ListV):
        if num(a.len) == 0 or num(b.len) == 0:
            return a.len == b.len
        if a.elem != b.elem:
            raise Unsupported("comparing lists of different element types", node)
        if a.arr.eq(b.arr) and a.off.eq(b.off):
            return a.len == b.len
        k = z3.Int(f"k!{next(_uid)}")
        return z3.And(a.len == b.len, z3.ForAll([k], z3.Implies(z3.And(0 <= k, k < a.len), a.at(k) == b.at(k))))
    if isinstance(a, TupleV) and isinstance(b, TupleV):
        if len(a.items) != len(b.items):
            return z3.BoolVal(False)
        return z3.And([equal(x, y, node) for x, y in zip(a.items, b.items)])
    if type_of(a) != type_of(b):
        raise Unsupported(f"comparing {show_type(type_of(a))} with {show_type(type_of(b))}", node)
    return z3.BoolVal(True) if a is NONE else a == b


def merge(c, a, b, node):
    if type_of(a) != type_of(b):
        raise Unsupported("both branches of a conditional expression must have the same type", node)
    if isinstance(a, ListV):
        return ListV(z3.If(c, a.arr, b.arr), z3.If(c, a.off, b.off), z3.If(c, a.len, b.len), a.elem)
    if isinstance(a, TupleV):
        return TupleV([merge(c, x, y, node) for x, y in zip(a.items, b.items)])
    return a if a is NONE else z3.If(c, a, b)


# Python rounds division toward minus infinity; SMT-LIB keeps the remainder non-negative.
# They agree for positive divisors and differ for negative ones.
def floordiv(a, b):
    if num(b) is not None and num(b) > 0:
        return a / b
    return z3.If(b > 0, a / b, z3.If(a % b == 0, a / b, a / b - 1))


def floormod(a, b):
    if num(b) is not None and num(b) > 0:
        return a % b
    return z3.If(b > 0, a % b, z3.If(a % b == 0, z3.IntVal(0), a % b + b))


# ---------------------------------------------------------------- sum and count over arrays

_IA = z3.ArraySort(z3.IntSort(), z3.IntSort())
SUM = z3.RecFunction("Sum", _IA, z3.IntSort(), z3.IntSort())
COUNT = z3.RecFunction("Count", _IA, z3.IntSort(), z3.IntSort(), z3.IntSort())
_a, _i, _x, _v, _n = z3.Const("a", _IA), z3.Int("i"), z3.Int("x"), z3.Int("v"), z3.Int("n")
z3.RecAddDefinition(SUM, [_a, _n], z3.If(_n <= 0, z3.IntVal(0), SUM(_a, _n - 1) + _a[_n - 1]))
z3.RecAddDefinition(COUNT, [_a, _v, _n], z3.If(
    _n <= 0, z3.IntVal(0), COUNT(_a, _v, _n - 1) + z3.If(_a[_n - 1] == _v, z3.IntVal(1), z3.IntVal(0))))

_b = lambda c: z3.If(c, z3.IntVal(1), z3.IntVal(0))
# What one write does to a sum or a count. Not taken on trust: tests/test_trust.py proves both by induction.
STORE_LEMMAS = {
    "sum": (lambda a, i, x, n: SUM(z3.Store(a, i, x), n) == z3.If(
        z3.And(0 <= i, i < n), SUM(a, n) - a[i] + x, SUM(a, n))),
    "count": (lambda a, i, x, v, n: COUNT(z3.Store(a, i, x), v, n) == z3.If(
        z3.And(0 <= i, i < n), COUNT(a, v, n) - _b(a[i] == v) + _b(x == v), COUNT(a, v, n))),
}
SUM_LEMMA = z3.ForAll([_a, _i, _x, _n], STORE_LEMMAS["sum"](_a, _i, _x, _n),
                      patterns=[SUM(z3.Store(_a, _i, _x), _n)])
COUNT_LEMMA = z3.ForAll([_a, _i, _x, _v, _n], STORE_LEMMAS["count"](_a, _i, _x, _v, _n),
                        patterns=[COUNT(z3.Store(_a, _i, _x), _v, _n)])


def window(fn, xs, *extra):
    hi = fn(xs.arr, *extra, add(xs.off, xs.len))
    return hi if num(xs.off) == 0 else hi - fn(xs.arr, *extra, xs.off)


# ---------------------------------------------------------------- execution state

@dataclass(frozen=True)
class Fact:
    expr: object
    tag: object = None          # which guessed invariant this came from, if any


class State:
    __slots__ = ("env", "old", "pc", "branch", "bound")

    def __init__(self, env, old, pc=(), branch=(), bound=frozenset()):
        self.env, self.old, self.pc, self.branch, self.bound = dict(env), old, list(pc), list(branch), bound

    def copy(self):
        return State(self.env, self.old, self.pc, self.branch, self.bound)

    def assume(self, e, tag=None):
        self.pc.append(Fact(e, tag))
        return self

    def choose(self, c):
        s = self.copy()
        s.branch.append(c)
        return s.assume(c)


@dataclass
class Obligation:
    kind: str                   # crash, postcondition, precondition, invariant, termination, contract, guess
    line: int
    text: str
    facts: list
    goal: object
    alt: object = None          # one of several interchangeable goals (termination measures)
    cand: object = None         # id of the guessed invariant this obligation is about
    scene: dict = field(default_factory=dict)   # variables worth showing if this gets stuck


class Theory:
    """Function symbols shared by all proofs of one module."""

    def __init__(self, module):
        self.module, self.id, self.symbols, self.proved = module, next(_uid), {}, set()

    def symbol(self, f):
        if f.name not in self.symbols:
            sorts = []
            for _, t in f.params:
                sorts += [z3.ArraySort(z3.IntSort(), sort_of(t[1])), z3.IntSort(), z3.IntSort()] \
                    if isinstance(t, tuple) else [sort_of(t)]
            self.symbols[f.name] = z3.Function(f"{f.name}!{self.id}", *sorts, sort_of(f.ret))
        return self.symbols[f.name]

    def reveal(self, f):
        """Give a proved, loop-free function its body as definition, so contracts can compute with it.
        Only sound because it was proved to terminate wherever its precondition holds."""
        sorts = [self.symbol(f).domain(i) for i in range(self.symbol(f).arity())]
        rec = z3.RecFunction(f"{f.name}.def!{self.id}", *sorts, sort_of(f.ret))
        outside = z3.Function(f"{f.name}.undefined!{self.id}", *sorts, sort_of(f.ret))
        self.symbols[f.name] = rec
        run = Executor(self, f, define=True)
        env, flat, ok = {}, [], []
        for i, (p, t) in enumerate(f.params):
            if isinstance(t, tuple):
                v = ListV(z3.Array(f"{p}?", z3.IntSort(), sort_of(t[1])), z3.Int(f"{p}?off"), z3.Int(f"{p}?len"), t[1])
                flat += v.flat()
                ok.append(v.len >= 0)
            else:
                v = z3.Const(f"{p}?", sort_of(t))
                flat.append(v)
            env[p] = v
        ok += [run.truth(run.contract(c.expr, State(env, env))) for c in f.requires]
        body = outside(*flat)
        for kind, st, value in reversed(run.block(f.body, State(env, env))):
            if kind == "return":
                body = z3.If(z3.And(st.branch), value, body) if st.branch else value
        z3.RecAddDefinition(rec, flat, z3.If(z3.And(ok), body, outside(*flat)) if ok else body)


# ---------------------------------------------------------------- the executor

class Executor:
    def __init__(self, theory, f, guesses=None, unroll=None, define=False):
        self.theory, self.module, self.f = theory, theory.module, f
        self.guesses = guesses or {}        # loop key -> {id: expr}
        self.measures = {}                  # loop key -> [expr], when the user gave none
        self.unroll, self.define = unroll, define
        self.obligations, self.ctx, self.bad_guesses = [], [], set()
        self.heads = {}                     # loop key -> (types at loop head, names changed by the loop)
        self.wd = "ignore" if define else "prove"
        self.sink, self.in_contract, self.names, self.paths = [], None, itertools.count(), 0
        self.uses, self.used_functions, self.obvious = set(), set(), 0
        self.arrivals = {}                  # first line of each branch -> facts on every way of getting there

    # -------- bookkeeping
    def fresh(self, t, name):
        return make(t, f"{name}#{next(self.names)}")

    def wrap(self, e):
        for item in reversed(self.ctx):
            e = z3.Implies(item[-1], e)
            if item[0] == "forall":
                e = z3.ForAll(item[1], e)
        return e

    def under(self, *item):
        ex = self

        class Ctx:
            def __enter__(self): ex.ctx.append(item)
            def __exit__(self, *a): ex.ctx.pop()
        return Ctx()

    def need(self, goal, kind, node, text, st):
        """Something evaluation relies on (an index in range, a nonzero divisor, a callee's precondition)."""
        if self.wd == "ignore":
            return
        goal = self.wrap(goal)
        if self.wd == "collect":
            self.sink.append(goal)
            return
        if self.in_contract:
            kind, text = "contract", f"the contract itself is well defined ({text}) in: {self.in_contract}"
        self.oblige(goal, kind, node, text, st)

    def oblige(self, goal, kind, node, text, st, **extra):
        if z3.is_true(z3.simplify(goal)) and not extra:
            self.obvious += 1
        else:
            scene = {k: v for k, v in st.env.items() if ":" not in k}
            self.obligations.append(Obligation(kind, getattr(node, "lineno", self.f.line), text,
                                               list(st.pc), goal, scene=scene, **extra))
        if not extra and not any(c[0] == "forall" for c in self.ctx):
            st.assume(goal)

    def branch(self, st, n=1):
        self.paths += n
        if self.paths > MAX_PATHS:
            raise Unsupported(f"more than {MAX_PATHS} paths; split the function into smaller ones", self.f.node)
        return st

    # -------- contracts
    def contract(self, expr, st, wd=None):
        saved = self.wd, self.in_contract
        self.wd, self.in_contract = wd or ("ignore" if self.define else self.wd), pretty(expr)
        try:
            return self.ev(expr, st)
        finally:
            self.wd, self.in_contract = saved

    def guess(self, expr, st):
        """A guessed invariant means: it is well defined here, and true."""
        saved, self.sink = self.sink, []
        try:
            v = self.truth(self.contract(expr, st, "collect"))
            return z3.And(self.sink + [v]) if self.sink else v
        finally:
            self.sink = saved

    # -------- whole function
    def start(self):
        env, facts = {}, []
        for p, t in self.f.params:
            env[p], more = make(t, p)
            facts += more
        st = State(env, dict(env))
        for e in facts:
            st.assume(e)
        for c in self.f.requires:
            st.assume(self.truth(self.contract(c.expr, st)))
        return st

    def run(self):
        f = self.f
        for p in self.block(f.body, self.start()):
            kind, st, value = p
            if kind == "raised":
                continue
            if kind in ("break", "continue"):
                raise Unsupported(f"{kind} outside a loop", f.node)
            if kind == "next":
                value = NONE
                if f.ret != "none":
                    self.oblige(z3.BoolVal(False), "crash", f.node, "every path returns a value", st)
                    continue
            if type_of(value) != f.ret:
                raise Unsupported(f"returns {show_type(type_of(value))} but is annotated "
                                  f"{show_type(f.ret)}", f.node)
            end = State(self.final_env(st, value), st.old, st.pc)
            for c in f.ensures:
                goal = self.truth(self.contract(c.expr, end))
                self.oblige(goal, "postcondition", c, c.text, end)
        return self

    def final_env(self, st, value):
        """In a postcondition a scalar parameter means the value passed in; a list means its final contents."""
        env = {p: (st.env[p] if isinstance(t, tuple) else st.old[p]) for p, t in self.f.params}
        env["result"] = value
        return env

    # -------- statements: each returns [(kind, state, value)]
    def block(self, stmts, st):
        live, done = [st], []
        for s in stmts:
            nxt = []
            for x in live:
                for out in self.stmt(s, x):
                    (nxt if out[0] == "next" else done).append(out[1] if out[0] == "next" else out)
            live = nxt
        return done + [("next", x, None) for x in live]

    def stmt(self, s, st):
        method = getattr(self, "s_" + type(s).__name__, None)
        if method is None:
            raise Unsupported(f"'{ast.unparse(s).splitlines()[0]}' is not supported", s)
        return method(s, st) or [("next", st, None)]

    def s_Pass(self, s, st):
        pass

    def s_Break(self, s, st):
        return [("break", st, None)]

    def s_Continue(self, s, st):
        return [("continue", st, None)]

    def s_Return(self, s, st):
        if s.value is None:
            return [("return", st, NONE)]
        parts = s.value.elts if isinstance(s.value, ast.Tuple) else [s.value]
        names = [p.id for p in parts if isinstance(p, ast.Name) and isinstance(st.env.get(p.id), ListV)]
        for n in names:
            if n in self.f.types:
                raise Unsupported(f"returning the parameter '{n}' would give the caller two names for one list; "
                                  f"return {n}[:] instead", s)
            if names.count(n) > 1:
                raise Unsupported(f"returning '{n}' twice would alias it", s)
        for p in parts:
            if not isinstance(p, ast.Name):
                self.no_alias(p, st)
        if isinstance(s.value, ast.Tuple):
            return [("return", st, TupleV([self.ev(p, st) for p in parts]))]
        return [("return", st, st.env[names[0]] if names else self.rhs(s.value, st))]

    def s_Assert(self, s, st):
        self.oblige(self.truth(self.ev(s.test, st)), "crash", s, f"assert {ast.unparse(s.test)}", st)

    def s_Raise(self, s, st):
        self.oblige(z3.BoolVal(False), "crash", s, f"'{ast.unparse(s)}' is never reached", st)
        return [("raised", st, None)]

    def s_If(self, s, st):
        c = self.truth(self.ev(s.test, st))
        known = z3.simplify(c)
        out = []
        for possible, side, stmts in ((not z3.is_false(known), c, s.body), (not z3.is_true(known), z3.Not(c), s.orelse)):
            ways = self.arrivals.setdefault(stmts[0].lineno, []) if stmts and not isinstance(stmts[0], ast.Raise) else []
            if possible:
                taken = self.branch(st.choose(side))
                ways.append(list(taken.pc))
                out += self.block(stmts, taken)
        return out

    def s_Expr(self, s, st):
        v = s.value
        if isinstance(v, ast.Constant):
            return
        if isinstance(v, ast.Call) and isinstance(v.func, ast.Name) and v.func.id in ("invariant", "decreases"):
            raise Unsupported(f"{v.func.id}(...) belongs at the very top of a loop body", s)
        self.rhs(v, st)

    def s_AnnAssign(self, s, st):
        if s.value is None or not isinstance(s.target, ast.Name):
            raise Unsupported("annotate variables where they are assigned", s)
        t = parse_type(s.annotation)
        if isinstance(s.value, ast.List) and not s.value.elts and isinstance(t, tuple):
            self.no_param_rebind(s.target, st)
            st.env[s.target.id] = self.empty(t[1])
            return
        self.s_Assign(ast.copy_location(ast.Assign([s.target], s.value), s), st)
        if type_of(st.env[s.target.id]) != t:
            raise Unsupported(f"annotated {show_type(t)} but the value is "
                              f"{show_type(type_of(st.env[s.target.id]))}", s)

    def s_Assign(self, s, st):
        if isinstance(s.value, ast.Tuple) and len(s.targets) == 1 and isinstance(s.targets[0], ast.Tuple):
            for e in s.value.elts:
                self.no_alias(e, st)
        else:
            self.no_alias(s.value, st)
        v = self.rhs(s.value, st)
        if len(s.targets) > 1 and not (is_int(v) or is_bool(v)):
            raise Unsupported("a = b = <list> gives one list two names", s)
        for t in s.targets:
            self.store(t, v, st)

    def s_AugAssign(self, s, st):
        op = ast.copy_location(ast.BinOp(ast.copy_location(self.as_load(s.target), s), s.op, s.value), s)
        if isinstance(s.target, ast.Name) and isinstance(st.env.get(s.target.id), ListV):
            raise Unsupported("+= on a list changes it in place; use append in a loop, or build a new list", s)
        self.store(s.target, self.ev(op, st), st)

    @staticmethod
    def as_load(t):
        if isinstance(t, ast.Name):
            return ast.copy_location(ast.Name(t.id, ast.Load()), t)
        if isinstance(t, ast.Subscript):
            return ast.copy_location(ast.Subscript(t.value, t.slice, ast.Load()), t)
        raise Unsupported("this assignment target is not supported", t)

    def no_alias(self, e, st):
        """Lists are modelled as values, which is only right while each list has exactly one name."""
        if isinstance(e, ast.Name) and isinstance(st.env.get(e.id), ListV):
            raise Unsupported(f"this gives the list '{e.id}' a second name; copy it with {e.id}[:]", e)
        if isinstance(e, ast.IfExp):
            self.no_alias(e.body, st)
            self.no_alias(e.orelse, st)
        if isinstance(e, (ast.Tuple, ast.List)):
            for x in e.elts:
                self.no_alias(x, st)

    def no_param_rebind(self, t, st):
        if isinstance(self.f.types.get(t.id), tuple):
            raise Unsupported(f"re-assigning the list parameter '{t.id}' is confusing in contracts; "
                              "use a new name", t)

    def store(self, t, v, st):
        if isinstance(t, (ast.Tuple, ast.List)):
            if not isinstance(v, TupleV) or len(v.items) != len(t.elts):
                raise Unsupported("can only unpack a tuple of matching size", t)
            for x, y in zip(t.elts, v.items):
                self.store(x, y, st)
        elif isinstance(t, ast.Name):
            self.no_param_rebind(t, st)
            if v is NONE:
                raise Unsupported("storing None is not supported", t)
            if isinstance(v, TupleV) and not all(is_int(i) or is_bool(i) for i in v.items):
                raise Unsupported("unpack a tuple that contains lists straight away: a, b = ...", t)
            if t.id in self.f.types and type_of(v) != self.f.types[t.id]:
                raise Unsupported(f"parameter '{t.id}' changes type", t)
            st.env[t.id] = v
        elif isinstance(t, ast.Subscript) and isinstance(t.value, ast.Name) and not isinstance(t.slice, ast.Slice):
            xs = self.ev(ast.copy_location(ast.Name(t.value.id, ast.Load()), t), st)
            if not isinstance(xs, ListV):
                raise Unsupported("item assignment needs a list", t)
            if type_of(v) != xs.elem:
                raise Unsupported(f"storing {show_type(type_of(v))} in a list[{xs.elem}]", t)
            st.env[t.value.id] = xs.put(self.index(xs, t, st), v)
        else:
            raise Unsupported(f"cannot assign to '{ast.unparse(t)}'", t)

    def rhs(self, e, st):
        """A right-hand side or bare expression: the only places where a call may change a list."""
        if isinstance(e, ast.Call):
            if isinstance(e.func, ast.Attribute) and e.func.attr in ("append", "pop"):
                return self.list_method(e, st)
            if isinstance(e.func, ast.Name) and e.func.id in self.module.functions:
                return self.call(self.module.functions[e.func.id], e, st, top=True)
        return self.ev(e, st)

    def list_method(self, e, st):
        if not isinstance(e.func.value, ast.Name) or e.keywords:
            raise Unsupported("append/pop only work on a named list", e)
        name, xs = e.func.value.id, self.ev(e.func.value, st)
        if not isinstance(xs, ListV):
            raise Unsupported(f".{e.func.attr} needs a list", e)
        if e.func.attr == "append" and len(e.args) == 1:
            v = self.ev(e.args[0], st)
            if type_of(v) != xs.elem:
                raise Unsupported(f"appending {show_type(type_of(v))} to a list[{xs.elem}]", e)
            grown = xs.put(xs.len, v)
            st.env[name] = ListV(grown.arr, xs.off, xs.len + 1, xs.elem)
            return NONE
        if e.func.attr == "pop" and not e.args:
            self.need(xs.len > 0, "crash", e, f"{name} is not empty when popped", st)
            st.env[name] = ListV(xs.arr, xs.off, xs.len - 1, xs.elem)
            return xs.at(xs.len - 1)
        raise Unsupported(f"{ast.unparse(e)}: only append(x) and pop() are supported", e)

    # -------- loops
    def s_While(self, s, st):
        return self.loop(s, st, None)

    def s_For(self, s, st):
        return self.loop(s, st, self.iteration(s, st))

    def iteration(self, s, st):
        """Describe a for loop as a hidden counter k running over range(lo, hi, step)."""
        it, zero, one = s.iter, z3.IntVal(0), z3.IntVal(1)
        if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "range":
            if not isinstance(s.target, ast.Name):
                raise Unsupported("range loops need a single loop variable", s)
            lo, hi, step = self.range_args(it, st)
            return dict(lo=lo, hi=hi, step=step, head={s.target.id: lambda k: k},
                        bind={s.target.id: lambda k: k}, names=[s.target.id])
        index = None
        if isinstance(it, ast.Call) and isinstance(it.func, ast.Name) and it.func.id == "enumerate":
            if len(it.args) != 1 or it.keywords or not isinstance(s.target, ast.Tuple) or len(s.target.elts) != 2 \
                    or not all(isinstance(t, ast.Name) for t in s.target.elts):
                raise Unsupported("write: for i, x in enumerate(xs)", s)
            index, elem, it = s.target.elts[0].id, s.target.elts[1].id, it.args[0]
        elif isinstance(s.target, ast.Name):
            elem = s.target.id
        else:
            raise Unsupported("unsupported loop target", s)
        rebound, written, _ = effects(s.body, self.module.functions)
        if isinstance(it, ast.Name) and it.id in rebound | written:
            raise Unsupported(f"'{it.id}' is changed while being iterated over", s)
        xs = self.ev(it, st)
        if not isinstance(xs, ListV):
            raise Unsupported(f"cannot iterate over {show_type(type_of(xs))}", s)
        head = {f"pos:{elem}": lambda k: k}
        bind = {elem: xs.at, f"pos:{elem}": lambda k: k}
        if index:
            head[index] = bind[index] = lambda k: k
        return dict(lo=zero, hi=xs.len, step=1, head=head, bind=bind, names=[n for n in (index, elem) if n])

    def range_args(self, call, st):
        args = [self.ev(a, st) for a in call.args]
        if call.keywords or not 1 <= len(args) <= 3 or not all(is_int(a) for a in args):
            raise Unsupported("range needs 1 to 3 integers", call)
        step = num(z3.simplify(args[2])) if len(args) == 3 else 1
        if not step:
            raise Unsupported("the step of range must be a nonzero constant", call)
        return (args[0], args[1], step) if len(args) > 1 else (z3.IntVal(0), args[0], step)

    def loop(self, s, st, it):
        if s.orelse:
            raise Unsupported("else on a loop is not supported", s)
        spec = self.f.loop_of(s)
        rebound, written, resized = effects(spec.body, self.module.functions)
        if it:
            rebound = rebound | set(it["names"])
            def more(k): return k < it["hi"] if it["step"] > 0 else k > it["hi"]
        def at_head(x, k):
            if it:
                for n in it["names"]:
                    x.env.pop(n, None)
                x.env.update({n: g(k) for n, g in it["head"].items()})
            return x
        def leave(x):
            if it:                       # after the loop the variable may never have been assigned
                for n in list(it["names"]) + list(it["head"]):
                    x.env.pop(n, None)
            return x
        def leave_early(x):              # after break it certainly was
            for n in (it["head"] if it else ()):
                if ":" in n:
                    x.env.pop(n, None)
            return x

        if self.unroll is not None:
            return self.unrolled(s, st, spec, it, more if it else None, at_head, leave, leave_early)

        first = at_head(st.copy(), it["lo"] if it else None)
        self.invariants(spec, first, "holds when the loop starts")

        h = st.copy()
        for n in (rebound | written) & set(h.env):
            if n in written and n not in rebound and n not in resized:
                v = h.env[n]             # only items were assigned: same length
                h.env[n] = ListV(self.fresh(("list", v.elem), n)[0].arr, v.off, v.len, v.elem)
            else:
                h.env[n], facts = self.fresh(type_of(h.env[n]), n)
                for e in facts:
                    h.assume(e)
        k = None
        if it:
            k, _ = self.fresh("int", it["names"][0])
            lo, hi, step = it["lo"], it["hi"], it["step"]
            h.assume(z3.And(k >= lo, z3.Or(k == lo, k < hi + step)) if step > 0 else
                     z3.And(k <= lo, z3.Or(k == lo, k > hi + step)))
            if abs(step) > 1:
                h.assume((k - lo) % abs(step) == 0)
        at_head(h, k)
        changed = (rebound | written) | ({n for n in it["head"]} if it else set())
        self.heads[spec.key] = ({n: type_of(v) for n, v in h.env.items()}, changed)
        self.invariants(spec, h, None)

        cond = more(k) if it else self.truth(self.ev(s.test, h))
        out = []
        if not z3.is_true(z3.simplify(cond)):
            out.append(("next", leave(self.branch(h.choose(z3.Not(cond)))), None))
        body = self.branch(h.choose(cond))
        before = self.loop_measures(spec, body) if not it else []
        if it:
            body.env.update({n: g(k) for n, g in it["bind"].items()})
        for kind, x, value in self.block(spec.body, body):
            if kind == "break":
                out.append(("next", leave_early(x), None))
            elif kind in ("return", "raised"):
                out.append((kind, x, value))
            else:
                for n, t in self.heads[spec.key][0].items():
                    if n in rebound and n in x.env and ":" not in n and not (it and n in it["names"]) \
                            and type_of(x.env[n]) != t:
                        raise Unsupported(f"'{n}' changes type inside the loop", s)
                at_head(x, k + it["step"] if it else None)
                self.invariants(spec, x, "is kept by every iteration")
                for i, (expr, m0) in enumerate(before):
                    m1 = self.measure(expr, x)
                    self.oblige(shrinks(m0, m1), "termination", s,
                                f"{ast.unparse(expr)} shrinks on every iteration and stays >= 0", x,
                                alt=(spec.key, i))
        return out

    def invariants(self, spec, st, phase):
        """phase None: assume them. Otherwise: they must hold here."""
        for c in spec.invariants:
            if phase is None:
                st.assume(self.truth(self.contract(c.expr, st, "ignore")))
            else:
                goal = self.truth(self.contract(c.expr, st))
                self.oblige(goal, "invariant", c, f"{c.text}  ({phase})", st)
        guesses = {i: g for i, g in self.guesses.get(spec.key, {}).items() if i not in self.bad_guesses}
        proved = []
        for i, g in guesses.items():
            try:
                e = self.guess(g, st)
            except (Unsupported, z3.Z3Exception):
                self.bad_guesses.add(i)
                continue
            if phase is None:
                st.assume(e, tag=i)
            else:
                proved.append((i, e, g))
        for i, e, g in proved:
            self.oblige(e, "guess", spec.node, pretty(g), st, cand=i)

    def loop_measures(self, spec, st):
        exprs = [spec.decreases.expr] if spec.decreases else self.measures.get(spec.key, [])
        if not exprs:
            self.oblige(z3.BoolVal(False), "termination", spec.node, "this loop always ends", st,
                        alt=(spec.key, 0))
        return [(e, self.measure(e, st)) for e in exprs]

    def measure(self, expr, st):
        v = self.contract(expr, st, "ignore")
        items = v.items if isinstance(v, TupleV) else [v]
        if not all(is_int(i) for i in items):
            raise Unsupported("decreases needs an integer or a tuple of integers", expr)
        return items

    def unrolled(self, s, st, spec, it, more, at_head, leave, leave_early):
        """Bounded search for real bugs: run the loop up to `unroll` times, no invariants assumed."""
        live, out = [(st, it["lo"] if it else None)], []
        for turn in range(self.unroll + 1):
            nxt = []
            for x, k in live:
                at_head(x, k)
                for c in spec.invariants:
                    self.oblige(self.truth(self.contract(c.expr, x)), "invariant", c, c.text, x)
                cond = more(k) if it else self.truth(self.ev(s.test, x))
                known = z3.simplify(cond)
                if not z3.is_true(known):
                    out.append(("next", leave(self.branch(x.choose(z3.Not(cond)))), None))
                if z3.is_false(known) or turn == self.unroll:
                    continue
                b = self.branch(x.choose(cond))
                if it:
                    b.env.update({n: g(k) for n, g in it["bind"].items()})
                for kind, y, value in self.block(spec.body, b):
                    if kind in ("return", "raised"):
                        out.append((kind, y, value))
                    elif kind == "break":
                        out.append(("next", leave_early(y), None))
                    else:
                        nxt.append((y, z3.simplify(k + it["step"]) if it else None))
            live = nxt
        return out

    # -------- expressions
    def truth(self, v):
        if is_bool(v):
            return v
        if is_int(v):
            return v != 0
        if isinstance(v, ListV):
            return v.len != 0
        raise Unsupported(f"{show_type(type_of(v))} used as a condition")

    def ev(self, e, st):
        method = getattr(self, "e_" + type(e).__name__, None)
        if method is None:
            raise Unsupported(f"'{ast.unparse(e)}' is not supported", e)
        return method(e, st)

    def e_Constant(self, e, st):
        if e.value is None:
            return NONE
        if type(e.value) is bool:
            return z3.BoolVal(e.value)
        if type(e.value) is int:
            return z3.IntVal(e.value)
        raise Unsupported(f"constant {e.value!r} is not supported", e)

    def e_Name(self, e, st):
        if e.id in st.env:
            return st.env[e.id]
        if e.id in self.module.constants:
            c = self.module.constants[e.id]
            return z3.BoolVal(c) if type(c) is bool else z3.IntVal(c)
        raise Unsupported(f"'{e.id}' may have no value here", e)

    def e_Tuple(self, e, st):
        return TupleV([self.ev(x, st) for x in e.elts])

    def empty(self, elem):
        return ListV(self.fresh(("list", elem), "empty")[0].arr, z3.IntVal(0), z3.IntVal(0), elem)

    def e_List(self, e, st):
        vals = [self.ev(x, st) for x in e.elts]
        kinds = {type_of(v) for v in vals} or {"int"}
        if len(kinds) != 1 or not kinds <= {"int", "bool"}:
            raise Unsupported("lists hold only ints or only bools", e)
        xs = self.empty(kinds.pop())
        for i, v in enumerate(vals):
            xs = xs.put(z3.IntVal(i), v)
        return ListV(xs.arr, xs.off, z3.IntVal(len(vals)), xs.elem)

    def e_UnaryOp(self, e, st):
        v = self.ev(e.operand, st)
        if isinstance(e.op, ast.Not):
            return z3.Not(self.truth(v))
        if is_int(v) and isinstance(e.op, (ast.USub, ast.UAdd)):
            return z3.simplify(-v) if num(v) is not None and isinstance(e.op, ast.USub) else \
                -v if isinstance(e.op, ast.USub) else v
        raise Unsupported(f"'{ast.unparse(e)}' is not supported", e)

    def e_BinOp(self, e, st):
        a, b, op = self.ev(e.left, st), self.ev(e.right, st), type(e.op)
        if is_int(a) and is_int(b):
            if op is ast.Add:
                return a + b
            if op is ast.Sub:
                return a - b
            if op is ast.Mult:
                return a * b
            if op in (ast.FloorDiv, ast.Mod):
                self.need(b != 0, "crash", e, f"'{ast.unparse(e.right)}' is not zero in {ast.unparse(e)}", st)
                return floordiv(a, b) if op is ast.FloorDiv else floormod(a, b)
            if op is ast.Pow and num(z3.simplify(b)) is not None and 0 <= num(z3.simplify(b)) <= 8:
                r = z3.IntVal(1)
                for i in range(num(z3.simplify(b))):
                    r = a if i == 0 else r * a
                return r
        if op is ast.Add and isinstance(a, ListV) and isinstance(b, ListV) and a.elem == b.elem:
            return self.build(a.elem, a.len + b.len, lambda k: z3.If(k < a.len, a.at(k), b.at(k - a.len)), st, e)
        if op is ast.Mult and isinstance(a, ListV) and is_int(b) and num(a.len) == 1:
            v = a.at(z3.IntVal(0))
            return ListV(z3.K(z3.IntSort(), v), z3.IntVal(0), z3.If(b > 0, b, z3.IntVal(0)), a.elem)
        raise Unsupported(f"'{ast.unparse(e)}' is not supported for "
                          f"{show_type(type_of(a))} and {show_type(type_of(b))}", e)

    def build(self, elem, length, item, st, node):
        """A new list described element by element."""
        if any(c[0] == "forall" for c in self.ctx) or self.wd == "collect" or self.define:
            raise Unsupported(f"'{ast.unparse(node)}' builds a list where none can be built", node)
        xs, _ = self.fresh(("list", elem), "new")
        k = z3.Int(f"k#{next(self.names)}")
        st.assume(z3.ForAll([k], z3.Implies(z3.And(0 <= k, k < length), xs.at(k) == item(k)), patterns=[xs.at(k)]))
        return ListV(xs.arr, xs.off, length, elem)

    def e_ListComp(self, e, st):
        if len(e.generators) != 1 or e.generators[0].ifs or not isinstance(e.generators[0].target, ast.Name):
            raise Unsupported("only [f(x) for x in xs] comprehensions are supported", e)
        g, k = e.generators[0], z3.Int(f"k#{next(self.names)}")
        inner, count, value = st.copy(), *self.source(g, st)
        inner.pc, inner.bound = st.pc, st.bound | {g.target.id}
        inner.env[g.target.id] = value(k)
        with self.under("forall", [k], z3.And(0 <= k, k < count)):
            v = self.ev(e.elt, inner)
        if type_of(v) not in ("int", "bool"):
            raise Unsupported("lists hold only ints or only bools", e)
        return self.build(type_of(v), count, lambda j: z3.substitute(v, (k, j)), st, e)

    def source(self, g, st):
        """What a comprehension runs over: (how many, k -> value)."""
        if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range":
            lo, hi, step = self.range_args(g.iter, st)
            if step != 1:
                raise Unsupported("comprehensions support only range steps of 1", g.iter)
            return z3.If(hi > lo, sub(hi, lo), z3.IntVal(0)), lambda k: add(lo, k)
        xs = self.ev(g.iter, st)
        if not isinstance(xs, ListV):
            raise Unsupported(f"cannot iterate over '{ast.unparse(g.iter)}'", g.iter)
        return xs.len, xs.at

    def e_BoolOp(self, e, st):
        both, out, depth = isinstance(e.op, ast.And), [], 0
        try:
            for v in e.values:
                t = self.ev(v, st)
                if not is_bool(t):
                    raise Unsupported(f"and/or need true/false operands, '{ast.unparse(v)}' is "
                                      f"{show_type(type_of(t))}", v)
                out.append(t)
                self.ctx.append(("guard", t if both else z3.Not(t)))
                depth += 1
        finally:
            del self.ctx[len(self.ctx) - depth:]
        return z3.And(out) if both else z3.Or(out)

    def e_Compare(self, e, st):
        left, out, depth = self.ev(e.left, st), [], 0
        try:
            for op, r in zip(e.ops, e.comparators):
                right = self.ev(r, st)
                out.append(self.compare(op, left, right, e))
                self.ctx.append(("guard", out[-1]))
                depth += 1
                left = right
        finally:
            del self.ctx[len(self.ctx) - depth:]
        return out[0] if len(out) == 1 else z3.And(out)

    def compare(self, op, a, b, node):
        if isinstance(op, ast.Eq):
            return equal(a, b, node)
        if isinstance(op, ast.NotEq):
            return z3.Not(equal(a, b, node))
        if isinstance(op, (ast.In, ast.NotIn)) and isinstance(b, ListV) and type_of(a) == b.elem:
            k = z3.Int(f"k#{next(self.names)}")
            found = z3.Exists([k], z3.And(0 <= k, k < b.len, b.at(k) == a))
            return found if isinstance(op, ast.In) else z3.Not(found)
        if is_int(a) and is_int(b):
            if isinstance(op, ast.Lt):
                return a < b
            if isinstance(op, ast.LtE):
                return a <= b
            if isinstance(op, ast.Gt):
                return a > b
            if isinstance(op, ast.GtE):
                return a >= b
        raise Unsupported(f"'{ast.unparse(node)}' is not supported for "
                          f"{show_type(type_of(a))} and {show_type(type_of(b))}", node)

    def e_IfExp(self, e, st):
        c = self.truth(self.ev(e.test, st))
        with self.under("guard", c):
            a = self.ev(e.body, st)
        with self.under("guard", z3.Not(c)):
            b = self.ev(e.orelse, st)
        return merge(c, a, b, e)

    def index(self, xs, e, st):
        """Python lets xs[-3] through. As a literal that is deliberate; as a computed value it is a bug."""
        i = self.ev(e.slice, st)
        if not is_int(i):
            raise Unsupported("indices must be integers", e)
        literal = isinstance(e.slice, ast.UnaryOp) and isinstance(e.slice.operand, ast.Constant)
        fixed = num(z3.simplify(i)) if literal else None
        if fixed is not None and fixed < 0:
            self.need(xs.len >= -fixed, "crash", e, f"{ast.unparse(e)} is in range", st)
            return xs.len + fixed
        self.need(z3.And(0 <= i, i < xs.len), "crash", e, f"{ast.unparse(e)} is in range", st)
        return i

    def e_Subscript(self, e, st):
        xs = self.ev(e.value, st)
        if isinstance(xs, TupleV):
            i = num(z3.simplify(self.ev(e.slice, st)))
            if i is None or not -len(xs.items) <= i < len(xs.items):
                raise Unsupported("tuple indices must be constants in range", e)
            return xs.items[i]
        if not isinstance(xs, ListV):
            raise Unsupported(f"cannot index {show_type(type_of(xs))}", e)
        if not isinstance(e.slice, ast.Slice):
            return xs.at(self.index(xs, e, st))
        if e.slice.step is not None:
            raise Unsupported("slice steps are not supported", e)

        def clamp(node, default):
            if node is None:
                return default
            v = self.ev(node, st)
            if not is_int(v):
                raise Unsupported("slice bounds must be integers", e)
            if num(v) == 0:
                return v
            v = z3.If(v < 0, v + xs.len, v)
            return z3.simplify(z3.If(v < 0, z3.IntVal(0), z3.If(v > xs.len, xs.len, v)))
        lo, hi = clamp(e.slice.lower, z3.IntVal(0)), clamp(e.slice.upper, xs.len)
        n = hi if num(lo) == 0 else z3.If(hi > lo, hi - lo, z3.IntVal(0))
        return ListV(xs.arr, add(xs.off, lo), n, xs.elem)

    # -------- calls
    def e_Call(self, e, st):
        if isinstance(e.func, ast.Attribute):
            xs = self.ev(e.func.value, st)
            if isinstance(xs, ListV) and not e.keywords:
                if e.func.attr == "copy" and not e.args:
                    return xs
                if e.func.attr == "count" and len(e.args) == 1 and xs.elem == "int":
                    v = self.ev(e.args[0], st)
                    if is_int(v):
                        self.uses.add("count")
                        return window(COUNT, xs, v)
            raise Unsupported(f"'{ast.unparse(e)}' is not supported here", e)
        if not isinstance(e.func, ast.Name):
            raise Unsupported(f"'{ast.unparse(e)}' is not supported", e)
        name = e.func.id
        if name in self.module.functions:
            return self.call(self.module.functions[name], e, st, top=False)
        if name in self.module.rejected:
            raise Unsupported(f"{name}() could not be checked: {self.module.rejected[name].message}", e)
        if e.keywords or any(isinstance(a, ast.Starred) for a in e.args):
            raise Unsupported(f"unsupported arguments in {ast.unparse(e)}", e)
        if name in SPEC_ONLY:
            if not self.in_contract and name != "permutation":
                raise Unsupported(f"{name}(...) only makes sense inside a contract", e)
            return getattr(self, "spec_" + name)(e, st)
        if name in ("all", "any"):
            return self.quantifier(e, st, name == "all")
        if name not in BUILTINS:
            raise Unsupported(f"{name}() has no contract here; add one, or @verify, so it can be relied on", e)
        args = [self.ev(a, st) for a in e.args]
        if name == "len" and len(args) == 1 and isinstance(args[0], ListV):
            return args[0].len
        if name == "abs" and len(args) == 1 and is_int(args[0]):
            return z3.If(args[0] >= 0, args[0], -args[0])
        if name in ("min", "max") and len(args) >= 2 and all(is_int(a) for a in args):
            r = args[0]
            for a in args[1:]:
                r = z3.If(a < r if name == "min" else a > r, a, r)
            return r
        if name == "sum" and len(args) == 1 and isinstance(args[0], ListV) and args[0].elem == "int":
            self.uses.add("sum")
            return window(SUM, args[0])
        if name == "list" and len(args) == 1 and isinstance(args[0], ListV):
            return args[0]
        if name == "list" and not args:
            return self.empty("int")
        if name == "int" and len(args) == 1 and (is_int(args[0]) or is_bool(args[0])):
            return args[0] if is_int(args[0]) else z3.If(args[0], z3.IntVal(1), z3.IntVal(0))
        if name == "bool" and len(args) == 1:
            return self.truth(args[0])
        raise Unsupported(f"'{ast.unparse(e)}' is not supported", e)

    def spec_implies(self, e, st):
        if len(e.args) != 2:
            raise Unsupported("implies takes two arguments", e)
        a = self.truth(self.ev(e.args[0], st))
        with self.under("guard", a):
            b = self.truth(self.ev(e.args[1], st))
        return z3.Implies(a, b)

    def spec_old(self, e, st):
        if len(e.args) != 1:
            raise Unsupported("old takes one argument", e)
        then = st.copy()
        then.pc = st.pc
        then.env.update({p: v for p, v in st.old.items() if p not in st.bound})
        return self.ev(e.args[0], then)

    def spec_pos(self, e, st):
        if len(e.args) == 1 and isinstance(e.args[0], ast.Name) and f"pos:{e.args[0].id}" in st.env:
            return st.env[f"pos:{e.args[0].id}"]
        raise Unsupported("pos(x) needs the variable of an enclosing 'for x in xs' loop", e)

    def spec_permutation(self, e, st):
        args = [self.ev(a, st) for a in e.args]
        if len(args) != 2 or not all(isinstance(a, ListV) and a.elem == "int" for a in args):
            raise Unsupported("permutation takes two lists of ints", e)
        self.uses.add("count")
        a, b = args
        v = z3.Int(f"v#{next(self.names)}")
        return z3.And(a.len == b.len, z3.ForAll([v], window(COUNT, a, v) == window(COUNT, b, v)))

    def quantifier(self, e, st, every):
        if len(e.args) != 1 or not isinstance(e.args[0], (ast.GeneratorExp, ast.ListComp)):
            raise Unsupported(f"write {e.func.id}(condition for ... in ...)", e)
        gen, inner, ks, conds, depth = e.args[0], st.copy(), [], [], 0
        inner.pc = st.pc
        try:
            for g in gen.generators:
                k = z3.Int(f"k#{next(self.names)}")
                if isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) and g.iter.func.id == "range":
                    lo, hi, step = self.range_args(g.iter, inner)
                    if step < 1:
                        raise Unsupported("quantifiers need a positive range step", e)
                    cond, value = z3.And(lo <= k, k < hi), {None: k}
                    if step > 1:
                        cond = z3.And(cond, (k - lo) % step == 0)
                elif isinstance(g.iter, ast.Call) and isinstance(g.iter.func, ast.Name) \
                        and g.iter.func.id == "enumerate" and len(g.iter.args) == 1:
                    xs = self.ev(g.iter.args[0], inner)
                    cond, value = z3.And(0 <= k, k < xs.len), {0: k, 1: xs.at(k)}
                else:
                    count, item = self.source(g, inner)
                    cond, value = z3.And(0 <= k, k < count), {None: item(k)}
                targets = {None: g.target} if None in value else dict(enumerate(getattr(g.target, "elts", [])))
                if set(targets) != set(value) or not all(isinstance(t, ast.Name) for t in targets.values()):
                    raise Unsupported("unsupported loop variables in quantifier", e)
                for i, t in targets.items():
                    inner.env[t.id] = value[i]
                    inner.bound = inner.bound | {t.id}
                ks.append(k)
                conds.append(cond)
                self.ctx.append(("forall", [k], cond))
                depth += 1
                for c in g.ifs:
                    c = self.truth(self.ev(c, inner))
                    conds.append(c)
                    self.ctx.append(("guard", c))
                    depth += 1
            body = self.truth(self.ev(gen.elt, inner))
        finally:
            del self.ctx[len(self.ctx) - depth:]
        return z3.ForAll(ks, z3.Implies(z3.And(conds), body)) if every else z3.Exists(ks, z3.And(conds + [body]))

    def call(self, g, e, st, top):
        """Callers see a function only through its contract."""
        nodes = bind_args(g, e)
        args = [self.ev(a, st) for a in nodes]
        for (p, t), v in zip(g.params, args):
            if type_of(v) != t:
                raise Unsupported(f"{g.name}({p}) wants {show_type(t)}, got {show_type(type_of(v))}", e)
        own = g is self.f or g.name == self.f.name
        if own and self.in_contract:
            raise Unsupported(f"the contract of {g.name} refers to {g.name} itself", e)
        self.used_functions.add(g.name)
        flat = [x for v in args for x in (v.flat() if isinstance(v, ListV) else [v])]
        if self.define:
            if not g.functional:
                raise Unsupported(f"{g.name} changes its arguments, so contracts cannot use it", e)
            return self.theory.symbol(g)(*flat)

        targets = {}
        if g.mutates:
            if not top or self.in_contract or self.ctx:
                raise Unsupported(f"{g.name} changes its arguments; call it as its own statement", e)
            lists = [n.id for n in nodes if isinstance(n, ast.Name) and isinstance(st.env.get(n.id), ListV)]
            for (p, _), n in zip(g.params, nodes):
                if p in g.mutates:
                    if not isinstance(n, ast.Name):
                        raise Unsupported(f"{g.name} changes '{p}'; pass a named list", e)
                    if lists.count(n.id) > 1:
                        raise Unsupported(f"'{n.id}' is passed twice to {g.name}, which changes it", e)
                    targets[p] = n.id

        before = dict(zip((p for p, _ in g.params), args))
        pre = State(before, before, st.pc)
        pre.pc = st.pc                    # share, so that facts learned here stay learned
        saved = self.ctx, self.in_contract
        conditions = []
        for c in g.requires:
            v = self.truth(self.contract(c.expr, pre, "ignore"))
            conditions.append(v)
            self.need(v, "precondition", e, f"{g.name} needs {c.text}", st)
        if own and self.unroll is None:
            self.recursion(g, e, pre, st)

        after = dict(before)
        for p in targets:
            v = before[p]
            fresh, facts = self.fresh(g.types[p], p)
            if p not in g.resizes:
                fresh, facts = ListV(fresh.arr, v.off, v.len, v.elem), []
            for f in facts:
                st.assume(f)
            after[p] = fresh
        if g.functional:
            result = self.theory.symbol(g)(*flat)
        else:
            if any(c[0] == "forall" for c in self.ctx) or self.in_contract:
                raise Unsupported(f"{g.name} returns {show_type(g.ret)}; it cannot be used here", e)
            result, facts = self.fresh(g.ret, g.name)
            for f in facts:
                st.assume(f)
        post = State({**after, "result": result}, before)
        post.pc = st.pc
        for c in g.ensures:
            v = self.truth(self.contract(c.expr, post, "ignore"))
            if self.wd != "prove" and conditions:
                v = z3.Implies(z3.And(conditions), v)
            st.assume(self.wrap(v))
        self.ctx, self.in_contract = saved
        for p, n in targets.items():
            st.env[n] = after[p]
        return result

    def recursion(self, g, e, pre, st):
        entry = State(st.old, st.old)
        exprs = [g.decreases.expr] if g.decreases else recursion_measures(g)
        for i, x in enumerate(exprs):
            goal = self.wrap(shrinks(self.measure(x, entry), self.measure(x, pre)))
            self.oblige(goal, "termination", e, f"{ast.unparse(x)} shrinks on every recursive call and stays >= 0",
                        st, alt=("recursion", i))
        if not exprs:
            self.oblige(z3.BoolVal(False), "termination", e, "this recursion always ends", st, alt=("recursion", 0))


def recursion_measures(g):
    ints = [p for p, t in g.params if t == "int"]
    lens = [f"len({p})" for p, t in g.params if isinstance(t, tuple)]
    texts = ints + lens + [f"{a} - {b}" for a in ints + lens for b in ints if a != b]
    return [ast.parse(t, mode="eval").body for t in texts[:12]]


def shrinks(before, after):
    """Lexicographic: some component drops while staying >= 0, and all earlier ones are unchanged."""
    cases, same = [], []
    for b, a in zip(before, after):
        cases.append(z3.And(same + [a < b, b >= 0]))
        same.append(a == b)
    return z3.Or(cases)
