"""What must be provable, and what must never be."""
import pytest
from helpers import check, one


# ---------- straight-line code ----------

def test_proves_a_true_postcondition():
    r = one('''
        @ensures("result >= x and result >= y")
        @ensures("result == x or result == y")
        def larger(x: int, y: int) -> int:
            if x > y:
                return x
            return y
    ''')
    assert r.verdict == "PROVED"

def test_refutes_with_an_input_that_really_fails():
    r = one('''
        @ensures("result >= x and result >= y")
        def larger(x: int, y: int) -> int:
            if x > y:
                return y
            return x
    ''')
    assert r.verdict == "REFUTED"
    x, y = r.counterexample.args
    assert not (min(x, y) >= x and min(x, y) >= y)

def test_finds_a_bug_that_random_testing_would_miss():
    r = one('''
        @ensures("result == 0")
        def rare(x: int) -> int:
            if x * 7 == 864197523 - 864197523 % 7:
                return 1
            return 0
    ''')
    assert r.verdict == "REFUTED"
    assert r.counterexample.args == [(864197523 - 864197523 % 7) // 7]

def test_division_follows_python_floor_semantics():
    r = one('''
        @requires("b != 0")
        @ensures("a == b * result[0] + result[1]")
        @ensures("implies(b > 0, 0 <= result[1] < b)")
        @ensures("implies(b < 0, b < result[1] <= 0)")
        def dm(a: int, b: int) -> tuple[int, int]:
            return a // b, a % b
    ''')
    assert r.verdict == "PROVED"

def test_missing_return_is_caught():
    r = one('''
        @ensures("result >= 0")
        def f(x: int) -> int:
            if x > 0:
                return x
    ''')
    assert r.verdict == "REFUTED"
    assert r.counterexample.args[0] <= 0


# ---------- crashes ----------

def test_division_by_zero():
    r = one('''
        @verify
        def f(a: int, b: int) -> int:
            return a // b
    ''')
    assert r.verdict == "REFUTED"
    assert r.counterexample.args[1] == 0

def test_index_out_of_range():
    r = one('''
        @verify
        def first(xs: list[int]) -> int:
            return xs[0]
    ''')
    assert r.verdict == "REFUTED"
    assert r.counterexample.args == [[]]

def test_silent_negative_wraparound_is_a_bug():
    r = one('''
        @requires("0 <= i < len(xs)")
        def previous(xs: list[int], i: int) -> int:
            return xs[i - 1]
    ''')
    assert r.verdict == "REFUTED"
    assert r.counterexample.args[1] == 0
    assert "negative" in r.counterexample.what

def test_literal_negative_index_is_fine():
    assert one('''
        @requires("len(xs) > 0")
        @ensures("result == xs[len(xs) - 1]")
        def last(xs: list[int]) -> int:
            return xs[-1]
    ''').verdict == "PROVED"

def test_short_circuit_protects_the_right_operand():
    assert one('''
        @verify
        def f(xs: list[int], i: int) -> bool:
            return 0 <= i and i < len(xs) and xs[i] > 0
    ''').verdict == "PROVED"

def test_raise_must_be_unreachable():
    ok = one('''
        @requires("n >= 0")
        def f(n: int) -> int:
            if n < 0:
                raise ValueError("negative")
            return n
    ''')
    bad = one('''
        @verify
        def f(n: int) -> int:
            if n < 0:
                raise ValueError("negative")
            return n
    ''')
    assert (ok.verdict, bad.verdict) == ("PROVED", "REFUTED")

def test_assert_is_proved_not_trusted():
    assert one('''
        @verify
        def f(n: int) -> int:
            assert n > 0
            return n
    ''').verdict == "REFUTED"


# ---------- loops ----------

def test_loop_with_written_invariant():
    assert one('''
        @requires("n >= 0")
        @ensures("2 * result == n * (n + 1)")
        def total(n: int) -> int:
            s = 0
            i = 0
            while i < n:
                invariant("0 <= i <= n and 2 * s == i * (i + 1)")
                decreases("n - i")
                i += 1
                s += i
            return s
    ''').verdict == "PROVED"

def test_false_invariant_is_reported_as_false():
    r = one('''
        @requires("n >= 0")
        @ensures("result == n")
        def count(n: int) -> int:
            i = 0
            while i < n:
                invariant("i < n")
                i += 1
            return i
    ''')
    assert r.verdict == "REFUTED"
    assert r.counterexample.kind == "invariant"

def test_infinite_loop_is_never_proved():
    r = one('''
        @ensures("result == 0")
        def spin(n: int) -> int:
            while n != 0:
                n -= 1
            return n
    ''')
    assert r.verdict != "PROVED"

def test_break_and_continue():
    assert one('''
        @ensures("result == -1 or (0 <= result < len(xs) and xs[result] == t)")
        def find(xs: list[int], t: int) -> int:
            at = -1
            for i in range(len(xs)):
                if xs[i] != t:
                    continue
                at = i
                break
            return at
    ''').verdict == "PROVED"

def test_loop_variable_after_loop_is_rejected():
    r = one('''
        @verify
        def f(n: int) -> int:
            for i in range(n):
                pass
            return i
    ''')
    assert r.verdict != "PROVED"


# ---------- calls and recursion ----------

def test_callers_rely_on_the_contract_not_the_body():
    rs = check('''
        @ensures("result >= 0")
        def size(x: int) -> int:
            return abs(x)

        @ensures("result >= 0")
        def fine(x: int) -> int:
            return size(x) + 1

        @requires("x >= 0")
        @ensures("result == x")
        def too_much(x: int) -> int:
            return size(x)
    ''')
    assert rs["fine"].verdict == "PROVED"
    assert rs["too_much"].verdict == "UNPROVED"      # true, but the contract does not say it

def test_precondition_checked_at_call_site():
    r = check('''
        @requires("d > 0")
        def half(n: int, d: int) -> int:
            return n // d

        @verify
        def caller(n: int) -> int:
            return half(n, n)
    ''')["caller"]
    assert r.verdict == "REFUTED"
    assert r.counterexample.kind == "precondition"

def test_recursion_needs_a_decreasing_measure():
    good = one('''
        @requires("n >= 0")
        @ensures("result == 2 * n")
        def dbl(n: int) -> int:
            if n == 0:
                return 0
            return 2 + dbl(n - 1)
    ''')
    bad = one('''
        @ensures("result == 12345")
        def lie(n: int) -> int:
            return lie(n)
    ''')
    assert good.verdict == "PROVED"
    assert bad.verdict != "PROVED"

def test_functions_can_be_used_inside_contracts():
    rs = check('''
        @requires("n >= 0")
        @ensures("result >= 1")
        def fact(n: int) -> int:
            if n == 0:
                return 1
            return n * fact(n - 1)

        @requires("n >= 0")
        @ensures("result == fact(n)")
        def fact_loop(n: int) -> int:
            acc = 1
            for i in range(1, n + 1):
                invariant("acc == fact(i - 1)")
                acc = acc * i
            return acc
    ''')
    assert rs["fact"].verdict == "PROVED"
    assert rs["fact_loop"].verdict == "PROVED"

def test_proof_resting_on_an_unproved_function_says_so():
    rs = check('''
        @ensures("result > x * x * x")
        def hope(x: int) -> int:
            return x * x * x

        @ensures("result > x * x * x")
        def user(x: int) -> int:
            return hope(x)
    ''')
    assert rs["hope"].verdict == "REFUTED"
    assert rs["user"].verdict != "PROVED"


# ---------- lists ----------

def test_in_place_mutation_is_visible_to_the_contract():
    r = one('''
        @requires("0 <= i < len(xs) and 0 <= j < len(xs)")
        @ensures("xs[i] == old(xs[j]) and xs[j] == old(xs[i])")
        @ensures("len(xs) == len(old(xs))")
        @ensures("permutation(xs, old(xs))")
        def swap(xs: list[int], i: int, j: int) -> None:
            xs[i], xs[j] = xs[j], xs[i]
    ''')
    assert r.verdict == "PROVED"

def test_mutating_call_forgets_old_contents():
    r = check('''
        @requires("len(xs) > 0")
        def zero(xs: list[int]) -> None:
            xs[0] = 0

        @requires("len(xs) > 0")
        @ensures("result == old(xs[0])")
        def f(xs: list[int]) -> int:
            zero(xs)
            return xs[0]
    ''')["f"]
    assert r.verdict == "REFUTED"

def test_aliasing_is_rejected_rather_than_mismodelled():
    for body in ("ys = xs\n            ys[0] = 1", "ys = zs = [1]\n            ys[0] = 2"):
        r = one(f'''
        @requires("len(xs) > 0")
        @ensures("xs == old(xs)")
        def f(xs: list[int]) -> None:
            {body}
        ''')
        assert r.verdict == "UNSUPPORTED"

def test_slices_clamp_like_python():
    assert one('''
        @ensures("implies(n >= 0 and n <= len(xs), len(result) == n)")
        @ensures("implies(n > len(xs), len(result) == len(xs))")
        @ensures("all(result[k] == xs[k] for k in range(len(result)))")
        def take(xs: list[int], n: int) -> list[int]:
            return xs[:n]
    ''').verdict == "PROVED"

def test_append_and_sum():
    assert one('''
        @ensures("sum(xs) == sum(old(xs)) + v")
        @ensures("len(xs) == len(old(xs)) + 1")
        def push(xs: list[int], v: int) -> None:
            xs.append(v)
    ''').verdict == "PROVED"


# ---------- refusing what it does not understand ----------

@pytest.mark.parametrize("body", [
    "return int(x / 2)",
    "return x << 1",
    "return eval('x')",
    "return (lambda: x)()",
    "return x if (y := x) else 0",
    "try:\n                return x\n            finally:\n                pass",
    "global q\n            return x",
    "return unknown(x)",
])
def test_unsupported_python_is_refused_not_guessed(body):
    r = one(f'''
        @verify
        def f(x: int) -> int:
            {body}
    ''')
    assert r.verdict == "UNSUPPORTED"
    assert r.reason and r.line

def test_unknown_decorators_are_refused():
    assert one('''
        import functools
        @functools.lru_cache
        @verify
        def f(x: int) -> int:
            return x
    ''').verdict == "UNSUPPORTED"

def test_broken_contract_expression_in_spec_is_not_silently_true():
    r = one('''
        @requires("xs[5] > 0")
        @ensures("result > 0")
        def f(xs: list[int]) -> int:
            return 1
    ''')
    assert r.verdict != "PROVED"
