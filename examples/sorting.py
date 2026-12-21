"""A full correctness proof of selection sort, in place: sorted, and the same elements."""
from formaly import *


@requires("0 <= start < len(xs)")
@ensures("start <= result < len(xs)")
@ensures("all(xs[result] <= xs[k] for k in range(start, len(xs)))")
@loose("ties may go either way")
def index_of_smallest(xs: list[int], start: int) -> int:
    at = start
    for i in range(start + 1, len(xs)):
        if xs[i] < xs[at]:
            at = i
    return at


@ensures("all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs)))")
@ensures("permutation(xs, old(xs))")
def selection_sort(xs: list[int]) -> None:
    for n in range(len(xs)):
        invariant("all(xs[i] <= xs[j] for i in range(n) for j in range(i, len(xs)))")
        m = index_of_smallest(xs, n)
        xs[n], xs[m] = xs[m], xs[n]
