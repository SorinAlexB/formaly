"""After 'PROVED': does the contract say what its author thinks it says?"""
from helpers import one

MAX = '''
    @requires("len(xs) > 0")
    @ensures("all(result >= x for x in xs)")
    {extra}
    def biggest(xs: list[int]) -> int:
        best = xs[0]
        for x in xs:
            if x > best:
                best = x
        return best
'''

def test_weak_contract_is_exposed_with_a_wrong_answer_it_accepts():
    r = one(MAX.format(extra=""), audit=True)
    assert r.verdict == "PROVED"
    gap = r.audit.gap
    assert not r.audit.complete
    xs, = gap.args
    assert gap.actual == max(xs)
    assert gap.accepted != max(xs) and all(gap.accepted >= x for x in xs)

def test_strengthened_contract_is_proved_complete():
    r = one(MAX.format(extra='@ensures("result in xs")'), audit=True)
    assert r.verdict == "PROVED"
    assert r.audit.complete and r.audit.gap is None

def test_shows_a_broken_program_the_contract_would_let_through():
    r = one('''
        @requires("price >= 0")
        @ensures("0 <= result <= price")
        def half_price(price: int) -> int:
            return price // 2
    ''', audit=True)
    s = r.audit.survivor
    assert s is not None
    assert s.original != s.mutated and s.expected != s.got

def test_sorting_without_permutation_is_a_gap():
    r = one('''
        @ensures("all(result[k] <= result[k + 1] for k in range(len(result) - 1))")
        def sort(xs: list[int]) -> list[int]:
            out: list[int] = []
            return out
    ''', audit=True)
    assert r.verdict == "PROVED"        # the famous joke: the empty list is always sorted
    assert r.audit.gap is not None

def test_in_place_functions_are_judged_by_the_final_list():
    r = one('''
        @ensures("len(xs) == len(old(xs))")
        def wipe(xs: list[int]) -> None:
            for i in range(len(xs)):
                xs[i] = 0
    ''', audit=True)
    assert r.audit.gap is not None

def test_unneeded_precondition_is_pointed_out():
    r = one('''
        @requires("x > 10")
        @requires("y != 0")
        @ensures("result == x // y")
        def f(x: int, y: int) -> int:
            return x // y
    ''', audit=True)
    assert r.audit.unneeded == ["x > 10"]

def test_function_without_promises_gets_no_strength_verdict():
    r = one('''
        @verify
        def f(x: int) -> int:
            return x
    ''', audit=True)
    assert r.audit.gap is None and not r.audit.complete and r.audit.no_promise

def test_second_solver_confirms():
    r = one(MAX.format(extra='@ensures("result in xs")'), second_opinion=True)
    assert r.verdict == "PROVED"
    assert r.agreement.get("agrees", 0) > 0 and not r.agreement.get("disagrees")

def test_code_that_can_never_run_is_reported():
    r = one('''
        @requires("x >= 0")
        @ensures("result == x + 1")
        def f(x: int) -> int:
            if x * 3 == 100:
                return 7
            return x + 1
    ''', audit=True)
    assert r.verdict == "PROVED"
    assert r.audit.dead == [r.line + 2]

def test_a_guard_that_only_raises_is_not_called_dead_code():
    r = one('''
        @requires("x >= 0")
        @ensures("result == x")
        def f(x: int) -> int:
            if x < 0:
                raise ValueError
            return x
    ''', audit=True)
    assert r.audit.dead == []

def test_facts_read_like_the_contracts_people_write():
    r = one(MAX.format(extra=""))
    assert "all(best >= k for k in xs[:pos(x)])" in [f.text for f in r.found_facts]

def test_second_solver_understands_recursive_definitions():
    r = one('''
        @requires("0 <= i < len(xs) and 0 <= j < len(xs)")
        @ensures("permutation(xs, old(xs))")
        def swap(xs: list[int], i: int, j: int) -> None:
            xs[i], xs[j] = xs[j], xs[i]
    ''', second_opinion=True)
    assert r.verdict == "PROVED"
    assert r.agreement == {"agrees": sum(r.agreement.values())}

def test_second_solver_failure_is_not_disguised_as_undecided(monkeypatch):
    from formaly import solver
    monkeypatch.setattr(solver, "to_cvc5", lambda text: "(this is not smt-lib")
    r = one('''
        @requires("x > 3")
        @ensures("result > 4")
        def f(x: int) -> int:
            return x + 1
    ''', second_opinion=True)
    assert r.agreement.get("error") and "undecided" not in r.agreement
