"""python -m formaly file.py"""
import argparse
import dataclasses
import json
import os
import sys

from .prover import PROVED, REFUTED, UNPROVED, UNSUPPORTED, VACUOUS, check_source

COLOUR = {PROVED: "32", REFUTED: "31", UNPROVED: "33", UNSUPPORTED: "35", VACUOUS: "31"}


def paint(text, code, on):
    return f"\033[{code}m{text}\033[0m" if on else text


def call(name, args):
    return f"{name}({', '.join(map(repr, args))})"


def show(value):
    if isinstance(value, dict):
        return ", ".join(f"{k} = {v!r}" for k, v in value.items())
    return repr(value)


def plural(n, word):
    return f"{n} {word}{'' if n == 1 else 's'}"


def describe(r, colour):
    lines = [f"{paint(r.verdict.ljust(11), COLOUR[r.verdict], colour)} {r.name}  (line {r.line}, {r.seconds:.1f}s)"]
    say = lambda text, depth=1: lines.append("  " * depth + text)
    if r.verdict == PROVED:
        say(f"Holds for every input. {plural(r.obligations, 'obligation')} proved.")
        if r.warning:
            say(f"Careful: {r.warning}.")
        if r.agreement:
            a = r.agreement
            say("Second solver (cvc5): " + ("not installed" if a.get("unavailable") else
                f"agrees on {a.get('agrees', 0)} of {sum(a.values())}"
                + "".join(f", {k} on {a[k]}" for k in ("undecided", "error") if a.get(k))))
    elif r.verdict == REFUTED:
        c = r.counterexample
        say(f"Fails on {call(r.name, c.args)}   (confirmed by running it)")
        say(f"line {c.line}: {c.what}")
    elif r.verdict == UNPROVED and r.stuck:
        s = r.stuck
        say("No failing input found, but no proof either. This is not a pass.")
        say(f"Stuck at line {s['line']}: {s['text']}")
        if s["scene"]:
            say("Situation the proof cannot rule out: " + ", ".join(f"{k} = {v!r}" for k, v in s["scene"].items()))
        if s["kind"] in ("invariant", "postcondition", "crash") and s["scene"]:
            say("If that situation is impossible, an invariant saying so should fix it.")
        if s["kind"] == "termination":
            say("Add decreases(\"...\") with an integer that shrinks each time.")
        if s["endless"]:
            say(f"It did not finish on {call(r.name, s['endless'])} within the step limit.")
    else:
        say(r.reason)
    if r.found_facts:
        say("Loop invariants found automatically:")
        for f in r.found_facts:
            say(f"line {f.line}: {f.text}", 2)
    if r.audit:
        lines += audit_lines(r, colour)
    return "\n".join(lines)


def audit_lines(r, colour):
    a, out = r.audit, []
    say = lambda text, depth=1: out.append("  " * depth + text)
    if a.no_promise:
        say("Contract: none. This only shows that it never crashes and always finishes.")
    elif a.complete:
        say(paint("Contract: complete.", "32", colour) + " Each input has exactly one acceptable answer (also proved).")
    elif a.gap or a.survivor:
        say(paint("Contract: leaves room for wrong answers.", "33", colour)
            + (f" Acknowledged: {a.acknowledged}" if a.acknowledged else ""))
        if a.gap:
            say(f"{call(r.name, a.gap.args)} gives {show(a.gap.actual)}, "
                f"but {show(a.gap.accepted)} would be accepted too", 2)
        if a.survivor:
            s = a.survivor
            say(f"This change to line {s.line} would also be PROVED:", 2)
            say(f"- {s.original}", 3)
            say(f"+ {s.mutated}", 3)
            say(f"{call(r.name, s.args)} would then give {show(s.got)} instead of {show(s.expected)}", 3)
    else:
        say("Contract: no gap found, though not proved complete.")
    if a.dead:
        say(f"Can never run: {'lines' if len(a.dead) > 1 else 'line'} {', '.join(map(str, a.dead))}, for any valid input")
    for c in a.unneeded:
        say(f"Not needed: requires(\"{c}\") - the proof works without it")
    return out


def main(argv=None):
    p = argparse.ArgumentParser(prog="formaly", description="Prove Python functions, then doubt the proofs.")
    p.add_argument("files", nargs="+")
    p.add_argument("-f", "--function", help="check only this function")
    p.add_argument("--no-audit", action="store_true", help="skip the contract audit")
    p.add_argument("--second-opinion", action="store_true", help="also put every solver query to cvc5")
    p.add_argument("--strict", action="store_true", help="also fail on weak contracts not marked @loose")
    p.add_argument("--timeout", type=float, default=6.0, help="seconds per solver query (default 6)")
    p.add_argument("--json", action="store_true")
    o = p.parse_args(argv)
    colour = sys.stdout.isatty() and "NO_COLOR" not in os.environ
    failed, reports = False, []
    for path in o.files:
        try:
            with open(path, encoding="utf-8") as fh:
                source = fh.read()
            rep = check_source(source, path, timeout=o.timeout, audit=not o.no_audit,
                               second_opinion=o.second_opinion, only=o.function)
        except (OSError, UnicodeDecodeError) as e:
            print(f"cannot read {path}: {e}", file=sys.stderr)
            return 2
        except SyntaxError as e:
            print(f"{path}:{e.lineno}: not valid Python: {e.msg}", file=sys.stderr)
            return 2
        if o.function and not rep.results:
            print(f"{path}: no checked function named {o.function}", file=sys.stderr)
            return 2
        reports.append(rep)
        weak = [r for r in rep.results if r.audit and (r.audit.gap or r.audit.survivor) and not r.audit.acknowledged]
        failed |= any(r.verdict != PROVED for r in rep.results) or (o.strict and bool(weak))
        if not o.json:
            print("\n\n".join(describe(r, colour) for r in rep.results) or "No functions with contracts found.")
            if rep.skipped:
                print(f"\nNot checked (no contract): {', '.join(rep.skipped)}")
            count = lambda v: sum(r.verdict == v for r in rep.results)
            print(f"\n{path}: " + (", ".join(f"{count(v)} {v.lower()}" for v in COLOUR if count(v)) or "nothing to check")
                  + (f"; {plural(len(weak), 'weak contract')}" if weak else ""))
    if o.json:
        rows = []
        for rep in reports:
            for r in rep.results:
                d = {k: v for k, v in vars(r).items() if k != "proof"}
                d["file"] = rep.path
                for k in ("counterexample", "audit"):
                    d[k] = dataclasses.asdict(d[k]) if d[k] else None
                d["found_facts"] = [dataclasses.asdict(x) for x in r.found_facts]
                rows.append(d)
        print(json.dumps({"functions": rows, "not_checked": [s for rep in reports for s in rep.skipped]}, indent=2))
    return 1 if failed else 0
