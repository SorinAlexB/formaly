"""Who verifies the verifier? Tests aimed at the one unforgivable error: 'PROVED' for something false."""
import ast
import copy
import os
import random

import pytest
import z3

from helpers import HEADER, check, one
from formaly.audit import mutants
from formaly.language import Unsupported, parse_module
from formaly.prover import check_source
from formaly.runtime import Runtime, generate
from formaly.solver import satisfiable
from formaly.symbolic import COUNT, STORE_LEMMAS, SUM, Executor, ListV, Theory
from test_invariants import CASES

ROUNDS = int(os.environ.get("FORMALY_FUZZ", "150"))
UNROLL = 8
SEED = int(os.environ.get("FORMALY_SEED", "20261222"))


# ---------- 1. the two axioms the solver is handed are theorems ----------

@pytest.mark.parametrize("name", ["sum", "count"])
def test_store_lemmas_hold_by_induction(name):
    a, (i, x, v, n) = z3.Const("a", z3.ArraySort(z3.IntSort(), z3.IntSort())), z3.Ints("i x v n")
    extra = [] if name == "sum" else [v]
    claim = lambda m: STORE_LEMMAS[name](a, i, x, *extra, m)
    base, step = z3.Solver(), z3.Solver()
    base.add(n <= 0, z3.Not(claim(n)))
    step.add(n > 0, claim(n - 1), z3.Not(claim(n)))
    assert base.check() == z3.unsat
    assert step.check() == z3.unsat


# ---------- 2. the model of Python agrees with Python ----------

class Gen:
    """Random programs in the supported subset, over ints a, b and a list xs."""

    def __init__(self, rng):
        self.r, self.loops = rng, 0

    def num(self, d=0):
        r = self.r
        if d > 2 or r.random() < 0.35:
            return r.choice(["a", "b", "c", "len(xs)", str(r.randrange(-4, 6))])
        op = r.choice(["+", "-", "*", "//", "%", "idx", "if", "min", "abs", "sum", "count", "last", "int"])
        x, y = self.num(d + 1), self.num(d + 1)
        return {"idx": f"xs[({x}) % 3]", "if": f"({x} if {self.cond(d + 1)} else {y})", "min": f"min({x}, {y})",
                "abs": f"abs({x})", "sum": f"sum(xs[{x}:{y}])", "count": f"xs.count({x})", "last": "xs[-1]",
                "int": f"int({self.cond(d + 1)})"}.get(op, f"({x} {op} {y})")

    def cond(self, d=0):
        r = self.r
        k = r.randrange(7)
        if d > 2 or k < 3:
            return f"{self.num(d + 1)} {r.choice(['<', '<=', '>', '>=', '==', '!='])} {self.num(d + 1)}"
        if k == 3:
            return f"({self.cond(d + 1)} {r.choice(['and', 'or'])} {self.cond(d + 1)})"
        if k == 4:
            return f"(not {self.cond(d + 1)})"
        if k == 5:
            return f"{self.num(d + 1)} in xs"
        return f"{r.choice(['all', 'any'])}(q {r.choice(['<', '>', '!='])} {self.num(d + 1)} for q in xs)"

    def stmts(self, depth, in_loop=False):
        out = []
        for _ in range(self.r.randrange(1, 4)):
            k = self.r.randrange(10)
            if k < 3:
                out.append(f"{self.r.choice('abc')} = {self.num()}")
            elif k == 3:
                out.append(f"{self.r.choice('abc')} {self.r.choice(['+=', '-=', '*='])} {self.num(2)}")
            elif k == 4:
                out.append(f"xs[{self.num(2)}] = {self.num(1)}")
            elif k == 5:
                out.append(self.r.choice([f"xs.append({self.num(1)})", "c = xs.pop()",
                                          "xs[0], xs[1] = xs[1], xs[0]", "a, b = b, a"]))
            elif k == 6 and depth < 2:
                out += [f"if {self.cond()}:"] + self.indent(self.stmts(depth + 1, in_loop))
                if self.r.random() < 0.5:
                    out += ["else:"] + self.indent(self.stmts(depth + 1, in_loop))
            elif k == 7 and self.loops < 2 and depth < 2:
                self.loops += 1
                head = self.r.choice([f"for i in range({self.num(3)}, {self.r.randrange(1, 4)}):",
                                      f"for i in range({self.r.randrange(4)}, -1, -1):",
                                      "for i, e in enumerate(xs[:3]):", "for e in xs[1:]:"])
                body = self.stmts(depth + 1, True)
                use = "c += e" if " e" in head.split(" in ")[0] else "c += i"
                out += [head] + self.indent([use] + body)
            elif k == 8 and in_loop:
                out += [f"if {self.cond()}:", "    " + self.r.choice(["break", "continue"])]
            elif k == 9:
                out += [f"if {self.cond()}:", f"    return {self.num()}"]
        return out or ["pass"]

    @staticmethod
    def indent(lines):
        return ["    " + x for x in lines]

    def program(self):
        body = self.stmts(0) + self.stmts(0) + [f"return {self.num()}"]
        return HEADER + "@verify\ndef f(a: int, b: int, xs: list[int]) -> int:\n" + \
            "\n".join(self.indent(["c = 0"] + body)) + "\n"


def model_agrees(module, f, args, want):
    """Fix the inputs, then ask the solver about the executor's formulas.
    want is ('crash',) or ('ok', result, final list); returns what the model says instead, or None."""
    ex = Executor(Theory(module), f, unroll=UNROLL)
    finals, original = [], ex.final_env
    ex.final_env = lambda st, value: finals.append((st, value)) or original(st, value)
    ex.run()
    env = ex.start().env
    fixed = [env["a"] == args[0], env["b"] == args[1], env["xs"].len == len(args[2])] + \
            [env["xs"].at(z3.IntVal(i)) == v for i, v in enumerate(args[2])]

    def possible(*constraints):
        answer, _ = satisfiable(fixed + list(constraints), (), 6000)
        assert answer != "unknown"
        return answer == "yes"
    crash = any(possible(*[x.expr for x in ob.facts], z3.Not(ob.goal)) for ob in ex.obligations)
    if crash or want == ("crash",):
        return None if crash == (want == ("crash",)) else f"crash={crash}"
    ways = [(st, value) for st, value in finals if possible(*[x.expr for x in st.pc])]
    if len(ways) != 1:
        return f"{len(ways)} feasible paths"
    (st, value), (_, result, final) = ways[0], want
    xs = st.env["xs"]
    same = z3.And([value == result, xs.len == len(final)] + [xs.at(z3.IntVal(i)) == v for i, v in enumerate(final)])
    return "a different result" if possible(*[x.expr for x in st.pc], z3.Not(same)) else None


def test_symbolic_execution_agrees_with_cpython_on_random_programs():
    rng, compared, crashes = random.Random(SEED), 0, 0
    for _ in range(ROUNDS):
        src = Gen(rng).program()
        module = parse_module(src)
        f = module.functions["f"]
        inputs = [[rng.randrange(-5, 7), rng.randrange(-5, 7), [rng.randrange(-4, 5) for _ in range(rng.randrange(5))]]
                  for _ in range(3)]
        for args in inputs:
            turns, longest = {}, [0]

            def count(event, k, env):
                turns[k] = 0 if event == "enter" else turns[k] + 1
                longest[0] = max(longest[0], turns[k])
            status, result, finals, violation = Runtime(module).run(f, args, probe=count)
            if longest[0] > UNROLL + 1:
                continue                                 # really ran longer than the model unrolls
            want = ("crash",) if status == "violation" else ("ok", result, finals[2])
            try:
                wrong = model_agrees(module, f, args, want)
            except Unsupported:
                break
            assert wrong is None, f"{src}\nargs={args}\nCPython: {want} {violation}\nmodel: {wrong}"
            compared += 1
            crashes += want == ("crash",)
    assert compared > ROUNDS and 0 < crashes < compared


def test_the_replay_runtime_agrees_with_uninstrumented_cpython():
    """Replay instruments the code, so check that this does not change what the code computes."""
    rng, same = random.Random(7), 0
    for _ in range(ROUNDS * 2):
        src = Gen(rng).program()
        module = parse_module(src)
        ns = {}
        exec(compile(src, "raw", "exec"), ns)
        for _ in range(4):
            args = [rng.randrange(-5, 7), rng.randrange(-5, 7), [rng.randrange(-4, 5) for _ in range(rng.randrange(5))]]
            status, result, finals, v = Runtime(module).run(module.functions["f"], args)
            raw = copy.deepcopy(args)
            try:
                plain = ns["f"](*raw)
            except Exception:
                assert status == "violation"
                continue
            if status == "violation":
                assert "negative index" in v.what       # the one deliberate difference
                continue
            assert (result, finals[2]) == (plain, raw[2]), src
            same += 1
    assert same > ROUNDS


# ---------- 3. broken programs are never proved ----------

EXTRA = {
"gcd": '''
    @requires("a >= 0 and b >= 0")
    @ensures("result >= 0")
    @ensures("implies(b == 0, result == a)")
    def gcd(a: int, b: int) -> int:
        while b != 0:
            a, b = b, a % b
        return a
''',
"clamp": '''
    @requires("lo <= hi")
    @ensures("lo <= result <= hi")
    @ensures("implies(lo <= x <= hi, result == x)")
    def clamp(x: int, lo: int, hi: int) -> int:
        return max(lo, min(x, hi))
''',
"negate": '''
    @ensures("all(xs[k] == -old(xs)[k] for k in range(len(xs)))")
    @ensures("len(xs) == len(old(xs))")
    def negate(xs: list[int]) -> None:
        for i in range(len(xs)):
            xs[i] = -xs[i]
''',
"count_down": '''
    @requires("n >= 0")
    @ensures("result == n")
    def count_down(n: int) -> int:
        if n == 0:
            return 0
        return 1 + count_down(n - 1)
''',
}

@pytest.mark.parametrize("name", list(CASES) + list(EXTRA))
def test_no_mutant_is_proved_and_then_caught_misbehaving(name):
    src = HEADER + __import__("textwrap").dedent({**CASES, **EXTRA}[name])
    module = parse_module(src)
    f = list(module.functions.values())[-1]
    proved = broken = 0
    for description, line, node in mutants(f):
        text = HEADER + ast.unparse(node)
        r = check_source(text, audit=False, timeout=1.0).results[-1]
        m = parse_module(text)
        if r.verdict == "REFUTED":
            broken += 1
            status, *_ = Runtime(m).run(m.functions[f.name], r.counterexample.args)
            assert status == "violation"                 # every reported bug is real
        if r.verdict != "PROVED":
            continue
        proved += 1
        g, rt = m.functions[f.name], Runtime(m)
        for args, _ in zip(generate(g, random.Random(description)), range(1500)):
            status, *_ = rt.run(g, args)
            assert status in ("ok", "invalid"), f"UNSOUND: proved, but fails on {args}\n{text}"
    assert broken > 0


class Tame(Gen):
    """Programs that rarely crash, so that the prover gets far enough to make a mistake."""

    def num(self, d=0):
        r = self.r
        if d > 1 or r.random() < 0.5:
            return r.choice(["a", "b", "c", "len(xs)", str(r.randrange(-3, 4))])
        x, y = self.num(d + 1), self.num(d + 1)
        return r.choice([f"({x} + {y})", f"({x} - {y})", f"min({x}, {y})", f"max({x}, {y})", f"abs({x})",
                         f"({x} % 3)", f"({x} // 2)", f"({x} if {self.cond(2)} else {y})"])

    def stmts(self, depth, in_loop=False):
        r, out = self.r, []
        for _ in range(r.randrange(1, 3)):
            k = r.randrange(8)
            if k < 3:
                out.append(f"{r.choice('abc')} = {self.num()}")
            elif k == 3:
                out += [f"if {self.cond(1)}:"] + self.indent(self.stmts(depth + 1, in_loop))
            elif k in (4, 5) and self.loops < 2 and depth < 2:
                self.loops += 1
                head = r.choice([f"for i in range({self.num(1)}):", "for i in range(len(xs)):", "for e in xs:",
                                 "while c < b:", f"for i in range({self.num(1)}, {self.num(1)}, 2):"])
                body = self.stmts(depth + 1, True)
                if head.startswith("while"):
                    body = [x for x in body if "continue" not in x] + ["c += 1"]
                elif "in range(len" in head and r.random() < 0.6:
                    body.append(f"xs[i] = {self.num(1)}")
                out += [head] + self.indent(body)
            elif k == 6 and in_loop:
                out += [f"if {self.cond(1)}:", "    break"]
            elif k == 7:
                out += [f"if {self.cond(1)}:", f"    return {self.num()}"]
        return out or ["c += 1"]

    def claim(self):
        r = self.r
        n = r.randrange(-3, 4)
        return r.choice([f"result >= {n}", f"result <= {n}", f"result != {n}", "result <= a", "result >= b",
                         "result == a", "result == b", "result <= len(old(xs))", "result >= old(a) - 1",
                         f"implies(a > {n}, result > {n})", f"implies(b <= {n}, result == {n})",
                         "len(xs) == len(old(xs))", "all(q >= 0 for q in xs)", "xs == old(xs)", "result in xs",
                         f"implies(len(xs) > 0, xs[0] >= {n})", "result == len(xs)", "sum(xs) == sum(old(xs))"])


def test_random_claims_about_random_programs_are_never_falsely_proved():
    rng, tally = random.Random(SEED + 1), {}
    for n in range(ROUNDS * 2):
        g = Tame(rng)
        src = g.program().replace("@verify", f'@requires("a <= 3")\n@ensures("{g.claim()}")')
        module = parse_module(src)
        # pool=2: the bug finder sees almost nothing, so a wrong proof would get through
        r = check_source(src, audit=False, pool=2, timeout=0.6).results[0]
        tally[r.verdict] = tally.get(r.verdict, 0) + 1
        if r.verdict != "PROVED":
            continue
        f, rt = module.functions["f"], Runtime(module)
        for args, _ in zip(generate(f, random.Random(n)), range(700)):
            status, *_ = rt.run(f, args)
            assert status in ("ok", "invalid"), f"UNSOUND: proved, but fails on {args}\n{src}"
    print(tally)
    assert tally.get("PROVED", 0) > ROUNDS // 10


# ---------- 4. classic ways to fool a verifier ----------

FALSE_CLAIMS = {
# The first two fail only on inputs no test would stumble on, so only the prover can object.
"callee precondition broken in a rare case": '''
    @requires("d > 0")
    @ensures("result == n // d")
    def share(n: int, d: int) -> int:
        return n // d

    @verify
    def f(n: int) -> int:
        if n * n == 7654321 * 7654321:
            return share(n, 0)
        return 0
''',
"rare break": '''
    @ensures("result == 0")
    def f(n: int) -> int:
        r = 0
        for i in range(n):
            if i == 7654321:
                r = 1
                break
        return r
''',
"assume false via own contract": '''
    @ensures("result != result")
    def f(n: int) -> int:
        return f(n)
''',
"recursion that grows": '''
    @ensures("result == 7")
    def f(n: int) -> int:
        if n == 0:
            return 7
        return f(n + 1)
''',
"negative measure": '''
    @decreases("n")
    @ensures("result == 7")
    def f(n: int) -> int:
        return f(n - 1)
''',
"loop with a constant measure": '''
    @ensures("False")
    def f(n: int) -> int:
        while n == n:
            decreases("5")
            n = n
        return 1
''',
"vacuous loop invariant": '''
    @ensures("result == 3")
    def f(n: int) -> int:
        i = 0
        for i in range(n):
            invariant("False")
        return 3
''',
"list changed under iteration": '''
    @ensures("result == 0")
    def f(xs: list[int]) -> int:
        n = 0
        for x in xs:
            if n < 5:
                xs.append(1)
                n += 1
        return n
''',
"variable from a loop that never ran": '''
    @ensures("True")
    def f(n: int) -> int:
        for i in range(n):
            y = 1
        return y
''',
"floor division like C": '''
    @requires("b != 0")
    @ensures("implies(a < 0 and b > 0, a // b == -((-a) // b))")
    def f(a: int, b: int) -> int:
        return 0
''',
"bounded ints": '''
    @ensures("result < 9223372036854775808")
    def f(a: int) -> int:
        return a + 1
''',
"bad call inside a quantifier": '''
    @requires("x > 0")
    @ensures("result == 10 // x")
    def g(x: int) -> int:
        return 10 // x

    @ensures("all(g(k) >= 0 for k in range(5))")
    def f(n: int) -> int:
        return n
''',
"contract contradicts itself outside its domain": '''
    @requires("n > 0")
    @ensures("result == n")
    def g(n: int) -> int:
        return n

    @ensures("implies(g(n) == n, result == 1)")
    def f(n: int) -> int:
        return 1 if n > 0 else 2
''',
}

@pytest.mark.parametrize("name", FALSE_CLAIMS)
def test_false_claims_are_not_proved(name):
    assert one(FALSE_CLAIMS[name], timeout=2.0).verdict != "PROVED"

def test_impossible_precondition_is_called_out():
    r = one('''
        @requires("n > 0 and n < 0")
        @ensures("result == 42")
        def f(n: int) -> int:
            return 1
    ''')
    assert r.verdict == "VACUOUS"
