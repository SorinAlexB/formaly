"""The examples do what their docstrings claim."""
import os

import pytest

from formaly.prover import check_source

HERE = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "examples")
EXPECT = {"basics.py": {"PROVED"}, "sorting.py": {"PROVED"}, "weak_contracts.py": {"PROVED"}, "buggy.py": {"REFUTED"}}

@pytest.mark.parametrize("name", sorted(os.listdir(HERE)))
def test_example(name):
    if not name.endswith(".py"):
        return
    with open(os.path.join(HERE, name)) as fh:
        verdicts = {r.name: r.verdict for r in check_source(fh.read(), name, audit=False).results}
    if name == "loops.py":
        assert verdicts.pop("collatz") == "UNPROVED"
    assert set(verdicts.values()) == EXPECT.get(name, {"PROVED"}), verdicts
