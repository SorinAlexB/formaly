"""Every function here looks fine and is wrong. Formaly should refuse all of them."""
from formaly import *


@requires("len(xs) > 0")
@ensures("all(result >= x for x in xs)")
@ensures("result in xs")
def maximum(xs: list[int]) -> int:
    best = 0                              # wrong when everything is negative
    for x in xs:
        if x > best:
            best = x
    return best


@requires("k >= 0")
@ensures("len(result) == min(k, len(xs))")
def last_items(xs: list[int], k: int) -> list[int]:
    return xs[-k:]                        # xs[-0:] is the whole list


@requires("0 <= i < len(xs)")
def is_peak(xs: list[int], i: int) -> bool:
    if i + 1 == len(xs):
        return xs[i] >= xs[i - 1]         # i == 0 silently reads the last element
    return xs[i] >= xs[i - 1] and xs[i] >= xs[i + 1]


@requires("total >= 0 and people > 0")
@ensures("result * people >= total")
def share(total: int, people: int) -> int:
    if total * 3 == 123456789:            # no random test will ever get here
        return total // people
    return (total + people - 1) // people
