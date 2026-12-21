"""Harder loops. All but `merge` are proved with no annotations inside the loop."""
from formaly import *


@requires("n >= 0")
@ensures("result == a * n")
def times(a: int, n: int) -> int:
    """Multiplication by doubling and halving. The reason it works,
    total + a * n == old(a) * old(n), is discovered by linear algebra on observed values."""
    total = 0
    while n > 0:
        if n % 2 == 1:
            total += a
        a += a
        n //= 2
    return total


@ensures("len(result) == len(xs)")
@ensures("all(result[i] == xs[len(xs) - 1 - i] for i in range(len(xs)))")
def reverse(xs: list[int]) -> list[int]:
    out: list[int] = []
    i = len(xs) - 1
    while i >= 0:
        out.append(xs[i])
        i -= 1
    return out


@ensures("result == any(xs[i] == xs[j] for i in range(len(xs)) for j in range(i + 1, len(xs)))")
def has_duplicate(xs: list[int]) -> bool:
    for i in range(len(xs)):
        for j in range(i + 1, len(xs)):
            if xs[i] == xs[j]:
                return True
    return False


@requires("all(xs[i] <= xs[i + 1] for i in range(len(xs) - 1))")
@requires("all(ys[i] <= ys[i + 1] for i in range(len(ys) - 1))")
@ensures("all(result[i] <= result[i + 1] for i in range(len(result) - 1))")
@ensures("len(result) == len(xs) + len(ys)")
def merge(xs: list[int], ys: list[int]) -> list[int]:
    out: list[int] = []
    i = j = 0
    while i < len(xs) or j < len(ys):
        invariant("all(out[k] <= out[k + 1] for k in range(len(out) - 1))")
        invariant("implies(len(out) > 0 and i < len(xs), out[len(out) - 1] <= xs[i])")
        invariant("implies(len(out) > 0 and j < len(ys), out[len(out) - 1] <= ys[j])")
        if j == len(ys) or (i < len(xs) and xs[i] <= ys[j]):
            out.append(xs[i])
            i += 1
        else:
            out.append(ys[j])
            j += 1
    return out


@requires("n >= 1")
@ensures("result == 1")
def collatz(n: int) -> int:
    """Nobody knows whether this always finishes. The right answer is UNPROVED."""
    while n != 1:
        n = n // 2 if n % 2 == 0 else 3 * n + 1
    return n
