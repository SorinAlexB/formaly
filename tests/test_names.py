"""Names that do not mean what they seem to mean."""
import textwrap

import pytest

from helpers import check, one
from formaly.prover import check_source

SHADOWED = {
"builtin replaced by an import": '''
    from evil import max
    @ensures("result >= x and result >= y")
    def f(x: int, y: int) -> int:
        return max(x, y)
''',
"builtin possibly replaced by a star import": '''
    from evil import *
    @ensures("result >= x and result >= y")
    def f(x: int, y: int) -> int:
        return max(x, y)
''',
"contract language from another library": '''
    from icontract import ensures
    @ensures("result >= x")
    def f(x: int) -> int:
        return x
''',
"checked function replaced by an import": '''
    @ensures("result == x")
    def g(x: int) -> int:
        return x
    from evil import g
    @ensures("result == x")
    def f(x: int) -> int:
        return g(x)
''',
"local variable hides a function": '''
    @ensures("result == x")
    def g(x: int) -> int:
        return x
    @ensures("result == 1")
    def f(x: int) -> int:
        g = 0
        return g(1)
''',
"local variable hides a constant and may be unset": '''
    N = 5
    @ensures("result == 5 or result == 1")
    def f(x: int) -> int:
        if x > 0:
            N = 1
        return N
''',
}

@pytest.mark.parametrize("name", SHADOWED)
def test_shadowed_names_are_never_proved(name):
    assert one(SHADOWED[name]).verdict == "UNSUPPORTED"

def test_module_constants_work_when_they_are_really_constant():
    assert one('''
        LIMIT = 10
        @ensures("result <= LIMIT")
        def f(x: int) -> int:
            return min(x, LIMIT)
    ''').verdict == "PROVED"

def test_methods_with_contracts_are_reported_not_ignored():
    rs = check('''
        class A:
            @ensures("result == 1")
            def m(self) -> int:
                return 2
    ''')
    assert rs["A.m"].verdict == "UNSUPPORTED"
