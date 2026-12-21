"""Loops with no annotations at all: the tool has to find the invariants itself."""
import pytest
from helpers import one
from formaly.infer import equations

CASES = {
"reverse": '''
    @ensures("len(result) == len(xs)")
    @ensures("all(result[i] == xs[len(xs) - 1 - i] for i in range(len(xs)))")
    def reverse(xs: list[int]) -> list[int]:
        out: list[int] = []
        i = len(xs) - 1
        while i >= 0:
            out.append(xs[i])
            i -= 1
        return out
''',
"russian_multiplication": '''
    @requires("n >= 0")
    @ensures("result == a * n")
    def times(a: int, n: int) -> int:
        total = 0
        while n > 0:
            if n % 2 == 1:
                total += a
            a += a
            n //= 2
        return total
''',
"two_pointers": '''
    @ensures("len(xs) == len(old(xs))")
    @ensures("all(xs[k] == old(xs)[len(xs) - 1 - k] for k in range(len(xs)))")
    def reverse_in_place(xs: list[int]) -> None:
        lo, hi = 0, len(xs) - 1
        while lo < hi:
            invariant("all(xs[k] == old(xs)[len(xs) - 1 - k] for k in range(lo))")
            invariant("all(xs[k] == old(xs)[len(xs) - 1 - k] for k in range(hi + 1, len(xs)))")
            invariant("all(xs[k] == old(xs)[k] for k in range(lo, hi + 1))")
            xs[lo], xs[hi] = xs[hi], xs[lo]
            lo += 1
            hi -= 1
''',
"maximum": '''
    @requires("len(xs) > 0")
    @ensures("all(result >= x for x in xs)")
    @ensures("result in xs")
    def maximum(xs: list[int]) -> int:
        best = xs[0]
        for i in range(1, len(xs)):
            if xs[i] > best:
                best = xs[i]
        return best
''',
"linear_search": '''
    @ensures("implies(result == -1, all(x != t for x in xs))")
    @ensures("implies(result != -1, 0 <= result < len(xs) and xs[result] == t)")
    def find(xs: list[int], t: int) -> int:
        for i in range(len(xs)):
            if xs[i] == t:
                return i
        return -1
''',
"binary_search": '''
    @requires("all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs)))")
    @ensures("implies(result == -1, all(x != t for x in xs))")
    @ensures("implies(result != -1, 0 <= result < len(xs) and xs[result] == t)")
    def bsearch(xs: list[int], t: int) -> int:
        lo, hi = 0, len(xs)
        while lo < hi:
            invariant("all(xs[k] < t for k in range(lo))")
            invariant("all(xs[k] > t for k in range(hi, len(xs)))")
            mid = (lo + hi) // 2
            if xs[mid] < t:
                lo = mid + 1
            elif xs[mid] > t:
                hi = mid
            else:
                return mid
        return -1
''',
"slow_divide": '''
    @requires("a >= 0 and b > 0")
    @ensures("a == b * result[0] + result[1]")
    @ensures("0 <= result[1] < b")
    def slow_divide(a: int, b: int) -> tuple[int, int]:
        q, r = 0, a
        while r >= b:
            r -= b
            q += 1
        return q, r
''',
"sum_loop": '''
    @ensures("result == sum(xs)")
    def total(xs: list[int]) -> int:
        t = 0
        for x in xs:
            t += x
        return t
''',
"is_sorted": '''
    @ensures("result == all(xs[k] <= xs[k + 1] for k in range(len(xs) - 1))")
    def is_sorted(xs: list[int]) -> bool:
        for i in range(len(xs) - 1):
            if xs[i] > xs[i + 1]:
                return False
        return True
''',
"copy": '''
    @ensures("result == xs")
    def copy(xs: list[int]) -> list[int]:
        out: list[int] = []
        for x in xs:
            out.append(x)
        return out
''',
"isqrt": '''
    @requires("n >= 0")
    @ensures("result * result <= n < (result + 1) * (result + 1)")
    @ensures("result >= 0")
    def isqrt(n: int) -> int:
        r = 0
        while (r + 1) * (r + 1) <= n:
            r += 1
        return r
''',
"fill": '''
    @ensures("all(x == v for x in xs)")
    @ensures("len(xs) == len(old(xs))")
    def fill(xs: list[int], v: int) -> None:
        for i in range(len(xs)):
            xs[i] = v
''',
}

@pytest.mark.parametrize("name", CASES)
def test_finds_the_invariants(name):
    r = one(CASES[name])
    assert r.verdict == "PROVED", r.explain()

def test_equations_are_true_of_the_data_they_came_from():
    rows = [(i, 7, 7 - i, i * i) for i in range(12)]
    found = equations({"i": True, "n": False, "left": True, "sq": True}, rows)
    assert found
    for text in found:
        assert all(eval(text, dict(zip(("i", "n", "left", "sq"), r))) for r in rows), text

def test_reports_the_facts_it_found():
    r = one(CASES["maximum"])
    facts = [f.text for f in r.found_facts]
    assert facts and any("best" in f for f in facts)
