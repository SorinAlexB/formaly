"""Every function here is PROVED, and every contract is too weak to mean much.
An ordinary verifier stops at 'proved'. This is where Formaly keeps going."""
from formaly import *


@requires("len(xs) > 0")
@ensures("all(result >= x for x in xs)")          # forgot: and it must come from the list
def maximum(xs: list[int]) -> int:
    best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best


@ensures("all(result[k] <= result[k + 1] for k in range(len(result) - 1))")   # forgot: same elements
def sort(xs: list[int]) -> list[int]:
    out: list[int] = []
    return out


@requires("price >= 0")
@requires("0 <= percent <= 100")
@ensures("0 <= result <= price")                  # says nothing about the actual discount
def discount(price: int, percent: int) -> int:
    return price - price * percent // 100


@requires("n >= 0")
@ensures("result == n * n")                       # the contract is fine; one line below is a leftover
def square(n: int) -> int:
    if n * 3 == 100:
        return 0
    return n * n


@requires("lo <= hi")
@requires("x >= 0")                               # nobody needs this
@ensures("lo <= result <= hi")
@ensures("implies(lo <= x <= hi, result == x)")
def clamp(x: int, lo: int, hi: int) -> int:
    return max(lo, min(x, hi))
