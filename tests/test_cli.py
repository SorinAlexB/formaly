import json
import os
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

def run(tmp_path, source, *flags):
    p = tmp_path / "code.py"
    p.write_text(source)
    return subprocess.run([sys.executable, "-m", "formaly", str(p), *flags], capture_output=True, text=True, cwd=ROOT)

GOOD = '''from formaly import *
@ensures("result == x")
def same(x: int) -> int:
    return x

def helper():
    pass
'''
WEAK = '''from formaly import *
@ensures("result >= x")
def up(x: int) -> int:
    return x + 1
'''

def test_exit_0_and_mentions_what_was_not_checked(tmp_path):
    r = run(tmp_path, GOOD)
    assert r.returncode == 0, r.stderr
    assert "PROVED" in r.stdout and "helper" in r.stdout

def test_exit_1_with_a_runnable_counterexample(tmp_path):
    r = run(tmp_path, GOOD.replace("return x", "return x + 1"))
    assert r.returncode == 1
    assert "same(0)" in r.stdout

def test_strict_fails_on_weak_contract_unless_acknowledged(tmp_path):
    assert run(tmp_path, WEAK).returncode == 0
    assert run(tmp_path, WEAK, "--strict").returncode == 1
    ok = WEAK.replace("@ensures", '@loose("any larger number will do")\n@ensures')
    assert run(tmp_path, ok, "--strict").returncode == 0

def test_json(tmp_path):
    data = json.loads(run(tmp_path, WEAK, "--json").stdout)
    f = data["functions"][0]
    assert f["name"] == "up" and f["verdict"] == "PROVED" and f["audit"]["gap"]

def test_exit_2_for_problems_with_the_file_itself(tmp_path):
    assert run(tmp_path, "def f(:\n").returncode == 2
    r = subprocess.run([sys.executable, "-m", "formaly", "nope.py"], capture_output=True, text=True, cwd=ROOT)
    assert r.returncode == 2 and "Traceback" not in r.stderr

def test_never_runs_the_module_itself(tmp_path):
    flag = tmp_path / "ran"
    run(tmp_path, GOOD + f"\nopen({str(flag)!r}, 'w').write('x')\n")
    assert not flag.exists()
