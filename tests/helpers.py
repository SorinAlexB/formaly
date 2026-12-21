import textwrap
from formaly.prover import check_source

HEADER = "from formaly import *\n"

def check(src, **options):
    """Verify a snippet; return {function name: Result}. Audit is off unless asked for."""
    options.setdefault("audit", False)
    return {r.name: r for r in check_source(HEADER + textwrap.dedent(src), **options).results}

def one(src, **options):
    results = check(src, **options)
    return list(results.values())[-1]
