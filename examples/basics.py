"""Things Formaly proves with little or no help. None of these loops has a hand-written
invariant except the binary search."""
from formaly import *


@requires("len(xs) > 0")
@ensures("all(result >= x for x in xs)")
@ensures("result in xs")
def maximum(xs: list[int]) -> int:
    best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best


@requires("n >= 0")
@ensures("result * result <= n < (result + 1) * (result + 1)")
@ensures("result >= 0")
def isqrt(n: int) -> int:
    r = 0
    while (r + 1) * (r + 1) <= n:
        r += 1
    return r


@requires("a >= 0 and b > 0")
@ensures("a == b * result[0] + result[1]")
@ensures("0 <= result[1] < b")
def slow_divide(a: int, b: int) -> tuple[int, int]:
    q, r = 0, a
    while r >= b:
        r -= b
        q += 1
    return q, r


@requires("all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs)))")
@ensures("implies(result == -1, t not in xs)")
@ensures("implies(result != -1, 0 <= result < len(xs) and xs[result] == t)")
@loose("with duplicates, any matching position will do")
def binary_search(xs: list[int], t: int) -> int:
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


# A function can serve as the specification of another one.
@requires("n >= 0")
@ensures("result >= 1")
@loose("used as a definition: contracts below see its body, not just this promise")
def factorial(n: int) -> int:
    if n == 0:
        return 1
    return n * factorial(n - 1)


@requires("n >= 0")
@ensures("result == factorial(n)")
def fast_factorial(n: int) -> int:
    acc = 1
    for i in range(1, n + 1):
        invariant("acc == factorial(i - 1)")
        acc *= i
    return acc
