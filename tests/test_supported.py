"""Every feature the README lists as supported works, and what it lists as unsupported is refused."""
import subprocess
import sys

import pytest

from helpers import check, one

PROVABLE = {
"list +": '''
    @ensures("len(result) == len(a) + len(b)")
    @ensures("all(result[i] == a[i] for i in range(len(a)))")
    @ensures("all(result[len(a) + i] == b[i] for i in range(len(b)))")
    def f(a: list[int], b: list[int]) -> list[int]:
        return a + b
''',
"[0] * n, also for negative n": '''
    @ensures("len(result) == max(n, 0)")
    @ensures("all(x == 7 for x in result)")
    def f(n: int) -> list[int]:
        return [7] * n
''',
"comprehension": '''
    @ensures("len(result) == len(xs)")
    @ensures("all(result[i] == xs[i] * 2 + 1 for i in range(len(xs)))")
    def f(xs: list[int]) -> list[int]:
        return [x * 2 + 1 for x in xs]
''',
"comprehension over range, giving bools": '''
    @requires("n >= 0")
    @ensures("len(result) == n and all(result[i] == (i % 2 == 0) for i in range(n))")
    def f(n: int) -> list[bool]:
        return [i % 2 == 0 for i in range(n)]
''',
"small powers": '''
    @ensures("result == x * x * x and implies(x >= 0, result >= 0)")
    def f(x: int) -> int:
        return x ** 3
''',
"bool lists and parameters": '''
    @ensures("result == any(b for b in flags) or result == default")
    def f(flags: list[bool], default: bool) -> bool:
        for b in flags:
            if b:
                return True
        return default
''',
"enumerate": '''
    @ensures("implies(result >= 0, result < len(xs) and xs[result] == 0)")
    def f(xs: list[int]) -> int:
        for i, x in enumerate(xs):
            if x == 0:
                return i
        return -1
''',
"copy, then change the copy": '''
    @requires("len(xs) > 0")
    @ensures("xs == old(xs) and result[0] == 5 and len(result) == len(xs)")
    def f(xs: list[int]) -> list[int]:
        ys = xs.copy()
        ys[0] = 5
        return ys
''',
"pop": '''
    @requires("len(xs) > 0")
    @ensures("result == old(xs[-1]) and len(xs) == len(old(xs)) - 1")
    def f(xs: list[int]) -> int:
        return xs.pop()
''',
"list literal and conditional expression": '''
    @ensures("result[0] <= result[1] and permutation(result, [a, b])")
    def f(a: int, b: int) -> list[int]:
        return [a if a <= b else b, b if a <= b else a]
''',
"counting down with range": '''
    @requires("n >= 0")
    @ensures("result == n")
    def f(n: int) -> int:
        c = 0
        for i in range(n, 0, -1):
            invariant("c == n - i")
            c += 1
        return c
''',
"measure compared part by part": '''
    @requires("m >= 0 and n >= 0")
    @ensures("result > 0")
    @decreases("m, n")
    def ackermann(m: int, n: int) -> int:
        if m == 0:
            return n + 1
        if n == 0:
            return ackermann(m - 1, 1)
        return ackermann(m - 1, ackermann(m, n - 1))
''',
"keyword arguments": '''
    @ensures("result == a - b")
    def minus(a: int, b: int) -> int:
        return a - b

    @ensures("result == y - x")
    def f(x: int, y: int) -> int:
        return minus(b=x, a=y)
''',
"quantifier with several for and if": '''
    @requires("all(xs[i] != xs[j] for i in range(len(xs)) for j in range(len(xs)) if i != j)")
    @requires("len(xs) >= 2")
    @ensures("result")
    def f(xs: list[int]) -> bool:
        return xs[0] != xs[1]
''',
}

@pytest.mark.parametrize("feature", PROVABLE)
def test_supported(feature):
    r = one(PROVABLE[feature])
    assert r.verdict == "PROVED", r.explain()

REFUSED = {
"string": '''
    @verify
    def f(x: str) -> int:
        return 1
''',
"dict": '''
    @verify
    def f(x: int) -> int:
        d = {1: 2}
        return x
''',
"print": '''
    @verify
    def f(x: int) -> int:
        print(x)
        return x
''',
"function without a contract": '''
    def g(x):
        return x
    @verify
    def f(x: int) -> int:
        return g(x)
''',
"slice step": '''
    @verify
    def f(xs: list[int]) -> list[int]:
        return xs[::2]
''',
}

@pytest.mark.parametrize("feature", REFUSED)
def test_refused(feature):
    assert one(REFUSED[feature]).verdict == "UNSUPPORTED"

def test_mutual_recursion_is_refused():
    rs = check('''
        @requires("n >= 0")
        @ensures("result == (n % 2 == 0)")
        def even(n: int) -> bool:
            return True if n == 0 else odd(n - 1)

        @requires("n >= 0")
        @ensures("result == (n % 2 == 1)")
        def odd(n: int) -> bool:
            return False if n == 0 else even(n - 1)
    ''')
    assert {r.verdict for r in rs.values()} == {"UNSUPPORTED"}

def test_importing_formaly_does_not_load_the_solver():
    code = "import sys, formaly; print('z3' in sys.modules)"
    import os
    root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    assert subprocess.run([sys.executable, "-c", code], capture_output=True, text=True, cwd=root).stdout.strip() == "False"
