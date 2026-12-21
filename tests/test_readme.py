"""The README shows real output: every complete example in it is run and compared."""
import os
import re

import pytest

from formaly.cli import describe
from formaly.prover import check_source

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
with open(os.path.join(ROOT, "README.md"), encoding="utf-8") as fh:
    TEXT = fh.read()
BLOCKS = re.findall(r"^```(\w*)\n(.*?)^```$", TEXT, re.S | re.M)
PROGRAMS = [(code, after) for (lang, code), after in zip(BLOCKS, BLOCKS[1:] + [("", "")])
            if lang == "python" and code.startswith("from formaly import")]
EXAMPLES = [(code, shown) for code, (lang, shown) in PROGRAMS if lang == "text"]


def timeless(s):
    return re.sub(r", \d+\.\ds\)", ")", s).strip()


def test_the_readme_has_examples():
    assert len(EXAMPLES) >= 6


@pytest.mark.parametrize("code, shown", EXAMPLES, ids=[re.findall(r"def (\w+)", c)[-1] for c, _ in EXAMPLES])
def test_example_gives_the_output_shown(code, shown):
    report = check_source(code)
    assert timeless("\n\n".join(describe(r, colour=False) for r in report.results)) == timeless(shown)


def test_binary_search_without_hints_is_stuck_where_the_text_says():
    (code,) = [code for code, (lang, _) in PROGRAMS if lang != "text"]
    r, = check_source(code).results
    assert r.verdict == "UNPROVED"
    assert r.stuck["text"] == "implies(result == -1, t not in xs)"


def test_every_option_is_documented():
    with open(os.path.join(ROOT, "formaly", "cli.py"), encoding="utf-8") as fh:
        for option in re.findall(r'"(--[a-z-]+)"', fh.read()):
            assert f"`{option}" in TEXT, option


def test_files_named_in_the_readme_exist():
    for path in re.findall(r"`((?:formaly|tests|examples)/\w+\.py)`", TEXT):
        assert os.path.exists(os.path.join(ROOT, path)), path
