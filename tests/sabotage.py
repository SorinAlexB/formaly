"""Tests the tests: plants a soundness bug in a copy of Formaly and checks that the suite notices.
Run:  python tests/sabotage.py        (a few minutes; not part of the normal suite)"""
import os
import shutil
import subprocess
import sys
import tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

BUGS = {
"division rounds like SMT-LIB, not like Python":
    ("z3.If(b > 0, a / b, z3.If(a % b == 0, a / b, a / b - 1))", "a / b"),
"modulo takes the wrong sign":
    ("z3.If(b > 0, a % b, z3.If(a % b == 0, z3.IntVal(0), a % b + b))", "a % b"),
"lists written in a loop are assumed unchanged":
    ("for n in (rebound | written) & set(h.env):", "for n in rebound & set(h.env):"),
"variables changed in a loop are assumed unchanged":
    ("for n in (rebound | written) & set(h.env):", "for n in written & set(h.env):"),
"slices do not clamp to the list":
    ("z3.If(v > xs.len, xs.len, v)", "v"),
"negative indices are allowed":
    ("self.need(z3.And(0 <= i, i < xs.len)", "self.need(z3.And(i < xs.len)"),
"a measure may drop below zero":
    ("cases.append(z3.And(same + [a < b, b >= 0]))", "cases.append(z3.And(same + [a < b]))"),
"invariants are not re-checked after an iteration":
    ('self.invariants(spec, x, "is kept by every iteration")', "pass"),
"a callee's precondition is ignored":
    ('self.need(v, "precondition", e, f"{g.name} needs {c.text}", st)', "pass"),
"aliasing goes unnoticed":
    ("if isinstance(e, ast.Name) and isinstance(st.env.get(e.id), ListV):\n            raise",
     "if False:\n            raise"),
"code after break is forgotten":
    ('if kind == "break":\n                out.append(("next", leave_early(x), None))',
     'if kind == "break":\n                pass'),
"early returns inside loops are forgotten":
    ('elif kind in ("return", "raised"):\n                out.append((kind, x, value))',
     'elif kind in ("return", "raised"):\n                pass'),
}


def plant(item):
    name, (old, new) = item
    with tempfile.TemporaryDirectory() as d:
        for part in ("formaly", "tests"):
            shutil.copytree(os.path.join(ROOT, part), os.path.join(d, part),
                            ignore=shutil.ignore_patterns("__pycache__", "sabotage.py"))
        path = os.path.join(d, "formaly", "symbolic.py")
        with open(path) as fh:
            text = fh.read()
        if old not in text:
            return name, "NOT PLANTED (source changed; update sabotage.py)"
        with open(path, "w") as fh:
            fh.write(text.replace(old, new))
        r = subprocess.run([sys.executable, "-m", "pytest", "-q", "-x", "-p", "no:cacheprovider", "tests/test_core.py",
                            "tests/test_trust.py"], cwd=d, capture_output=True, text=True,
                           env={**os.environ, "FORMALY_FUZZ": "120"})
        failed = [line.split("::")[1].split(" ")[0] for line in r.stdout.splitlines() if line.startswith("FAILED")]
        return name, f"caught by {failed[0]}" if failed else "MISSED"


if __name__ == "__main__":
    missed = 0
    with ThreadPoolExecutor(os.cpu_count()) as pool:
        chosen = {n: b for n, b in BUGS.items() if all(w in n for w in sys.argv[1:])}
        for name, outcome in pool.map(plant, chosen.items()):
            missed += "caught" not in outcome
            print(f"{name:52} {outcome}", flush=True)
    print(f"\n{len(chosen) - missed} of {len(chosen)} planted bugs caught")
    sys.exit(bool(missed))
