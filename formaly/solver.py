"""Asks Z3 whether an obligation can fail, and optionally asks cvc5 to agree."""
import re
import time

import z3

from .symbolic import COUNT_LEMMA, SUM_LEMMA

# Tried in order. The first only instantiates quantifiers by pattern: quick when it works.
# The others can also build counter-models or use a different arithmetic engine.
TACTICS = [({"smt.mbqi": False, "smt.auto_config": False}, 0.25), ({}, 1.0), ({"smt.arith.solver": 2}, 0.5)]


class Stats:
    def __init__(self):
        self.queries, self.seconds = 0, 0.0


stats = Stats()


def build(facts, goal, uses, options=None, timeout=None, track=False):
    s = z3.Solver()
    if options:
        s.set(**options)
    if timeout:
        s.set("timeout", max(50, int(timeout)))
    tags = {}
    for lemma, name in ((SUM_LEMMA, "sum"), (COUNT_LEMMA, "count")):
        if name in uses:
            s.add(lemma)
    for f in facts:
        if track and f.tag is not None:
            p = z3.Bool(f"tag{len(tags)}")
            tags[str(p)] = f.tag
            s.assert_and_track(f.expr, p)
        else:
            s.add(f.expr)
    s.add(z3.Not(goal))
    return s, tags


def prove(facts, goal, uses=(), timeout=6000, attempts=None):
    """('proved', tags of guessed invariants it relied on) | ('refuted', model) | ('unknown', None)"""
    t0 = time.time()
    stats.queries += 1
    try:
        if any(f.tag is not None for f in facts):       # guesses can distract; first see if they are needed
            s, _ = build([f for f in facts if f.tag is None], goal, uses, TACTICS[0][0], timeout / 6)
            if s.check() == z3.unsat:
                return "proved", set()
        for options, share in TACTICS[:attempts]:
            s, tags = build(facts, goal, uses, options, timeout * share, track=True)
            try:
                r = s.check()
            except z3.Z3Exception:
                continue
            if r == z3.unsat:
                return "proved", {tags[str(p)] for p in s.unsat_core() if str(p) in tags}
            if r == z3.sat:
                return "refuted", s.model()
        return "unknown", None
    finally:
        stats.seconds += time.time() - t0


def satisfiable(constraints, uses=(), timeout=2000):
    """'yes' with a model, 'no', or 'unknown'."""
    s = z3.Solver()
    s.set("timeout", int(timeout))
    for lemma, name in ((SUM_LEMMA, "sum"), (COUNT_LEMMA, "count")):
        if name in uses:
            s.add(lemma)
    s.add(*constraints)
    try:
        r = s.check()
    except z3.Z3Exception:
        return "unknown", None
    return ("yes", s.model()) if r == z3.sat else ("no", None) if r == z3.unsat else ("unknown", None)


def to_cvc5(text):
    """Z3 prints calls to recursive functions as ((_ f 0) x), which is not standard SMT-LIB."""
    return "(set-logic ALL)\n" + re.sub(r"\(_ (\|[^|]+\||[^\s()|]+) 0\)", r"\1", text)


def second_opinion(ob, uses, timeout=5000):
    """The same question put to cvc5, a separate codebase:
    'agrees', 'disagrees', 'undecided', 'error' (it could not read the question) or 'unavailable'."""
    try:
        import cvc5
    except ImportError:
        return "unavailable"
    s, _ = build(ob.facts, ob.goal, uses)
    text = to_cvc5(s.to_smt2())
    for enumerate_terms in ("false", "true"):          # the second try is slower but decides more
        try:
            solver = cvc5.Solver(cvc5.TermManager()) if hasattr(cvc5, "TermManager") else cvc5.Solver()
            solver.setOption("tlimit-per", str(int(timeout)))
            solver.setOption("enum-inst", enumerate_terms)
            parser = cvc5.InputParser(solver)
            parser.setStringInput(cvc5.InputLanguage.SMT_LIB_2_6, text, "obligation")
            symbols, answer = parser.getSymbolManager(), ""
            while True:
                c = parser.nextCommand()
                if c.isNull():
                    break
                answer += c.invoke(solver, symbols)
        except RuntimeError:
            return "error"
        words = answer.split()
        if "unsat" in words:
            return "agrees"
        if "sat" in words:
            return "disagrees"
    return "undecided"
