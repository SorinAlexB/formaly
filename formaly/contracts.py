"""What user code imports. Everything here is a no-op at run time: contracts are
strings, so decorated functions cost nothing extra in production."""

__all__ = ["requires", "ensures", "decreases", "invariant", "verify", "loose", "permutation"]


def requires(condition):
    """What callers must guarantee."""
    return lambda fn: fn


def ensures(condition):
    """What the function promises. `result` is the return value, `old(e)` is e on entry."""
    return lambda fn: fn


def decreases(measure):
    """An integer (or "a, b" lexicographic tuple) that shrinks on every recursion or iteration.
    Works as a decorator, or as the first statement of a while loop."""
    return lambda fn: fn


def loose(reason):
    """Acknowledge that several different answers are acceptable, so --strict will not complain."""
    return lambda fn: fn


def verify(fn):
    """Check a function that has no contract: it never crashes and always terminates."""
    return fn


def invariant(condition):
    """First statement(s) of a loop: true every time the loop is about to test its condition."""


def permutation(xs, ys):
    """Same elements, same number of times each."""
    return sorted(xs) == sorted(ys)
