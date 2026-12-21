"""Puts the pieces together: search for a real failure, look for invariants, prove, and report."""
import ast
import itertools
import random
import time
from dataclasses import dataclass, field

import z3

from . import infer, solver
from .language import Unsupported, parse_module, pretty
from .runtime import Runtime, constants_in, generate, shrink, size
from .symbolic import Executor, ListV, State, Theory, TupleV, is_bool

PROVED, REFUTED, UNPROVED, UNSUPPORTED, VACUOUS = "PROVED", "REFUTED", "UNPROVED", "UNSUPPORTED", "VACUOUS"


@dataclass
class Options:
    timeout: float = 6.0            # seconds per solver query
    audit: bool = True
    second_opinion: bool = False
    pool: int = 160                 # concrete inputs tried per function
    hunt: bool = True               # when a proof fails, search for a real failing input
    only: str = None


@dataclass
class Counterexample:
    args: list
    kind: str
    line: int
    what: str


@dataclass
class FoundFact:
    line: int
    text: str


@dataclass
class Result:
    name: str
    line: int
    verdict: str
    reason: str = ""
    counterexample: Counterexample = None
    stuck: dict = None                                  # why an UNPROVED function is unproved
    found_facts: list = field(default_factory=list)     # invariants the tool had to discover
    obligations: int = 0
    assumes: list = field(default_factory=list)         # unproved functions this proof leans on
    audit: object = None
    agreement: dict = None                              # second solver: agrees / undecided / disagrees
    seconds: float = 0.0
    tried: int = 0
    warning: str = ""

    def explain(self):
        bits = [f"{self.name}: {self.verdict} {self.reason}"]
        if self.counterexample:
            bits.append(f"{self.counterexample}")
        if self.stuck:
            bits.append(f"stuck on {self.stuck}")
        return "\n".join(bits)


@dataclass
class Report:
    path: str
    results: list
    skipped: list


class Context:
    def __init__(self, module, options):
        self.module, self.options = module, options
        self.theory, self.runtime = Theory(module), Runtime(module)
        self.verdicts, self.pools = {}, {}


def check_source(source, path="<source>", **options):
    opts = Options(**options)
    module = parse_module(source, path)
    ctx = Context(module, opts)
    order, cyclic = schedule(module)
    results = {}
    for name, err in module.rejected.items():
        results[name] = Result(name, err.line, UNSUPPORTED, err.message)
        ctx.verdicts[name] = UNSUPPORTED
    in_contracts = used_in_contracts(module)
    wanted = None if not opts.only else needed(module, opts.only)
    for name in order:
        f = module.functions[name]
        if wanted is not None and name not in wanted:
            continue
        if name in cyclic:
            results[name] = Result(name, f.line, UNSUPPORTED, "mutual recursion is not supported")
        else:
            results[name] = verify(ctx, f)
        ctx.verdicts[name] = results[name].verdict
        if results[name].verdict == PROVED and name in in_contracts and f.functional and not f.loops:
            keep = ctx.theory.symbols.get(name)
            try:
                ctx.theory.reveal(f)
            except (Unsupported, z3.Z3Exception):
                if keep is not None:
                    ctx.theory.symbols[name] = keep
                else:
                    ctx.theory.symbols.pop(name, None)
    if opts.audit:
        from .audit import audit
        for r in results.values():
            if r.verdict == PROVED and (not opts.only or r.name == opts.only):
                r.audit = audit(ctx, module.functions[r.name], r)
    return Report(path, sorted((r for r in results.values() if not opts.only or r.name == opts.only),
                               key=lambda r: r.line or 0), module.skipped)


def schedule(module):
    """Callees first. Returns the order and the functions caught in a cycle (other than self-recursion)."""
    order, cyclic, state = [], set(), {}

    def visit(n, trail):
        if n in trail:
            cyclic.update(trail[trail.index(n):] if trail[-1] != n else [])
            return
        if n in state or n not in module.functions:
            return
        for c in sorted(module.callees(module.functions[n])):
            visit(c, trail + [n])
        if n not in state:
            state[n] = True
            order.append(n)
    for n in module.functions:
        visit(n, [])
    return order, cyclic


def needed(module, name):
    out, todo = set(), [name]
    while todo:
        n = todo.pop()
        if n not in out and n in module.functions:
            out.add(n)
            todo += module.callees(module.functions[n])
    return out


def used_in_contracts(module):
    out = set()
    for f in module.functions.values():
        out |= module.callees(f, contracts=True, body=False)
    grown = True
    while grown:                     # a function used in a contract drags its own callees along
        more = {c for n in out if n in module.functions for c in module.callees(module.functions[n], contracts=False)}
        grown = not more <= out
        out |= more
    return out


# ---------------------------------------------------------------- inputs

def concrete(model, v):
    def val(e):
        e = model.eval(e, model_completion=True)
        return z3.is_true(e) if is_bool(e) else e.as_long()
    if isinstance(v, ListV):
        n = val(v.len)
        if not 0 <= n <= 60:
            raise ValueError("unreasonable list")
        return [val(v.at(z3.IntVal(i))) for i in range(n)]
    if isinstance(v, TupleV):
        return tuple(concrete(model, i) for i in v.items)
    return val(v)


def inputs_from(model, ex, f):
    try:
        env = ex.start().env
        return [concrete(model, env[p]) for p, _ in f.params]
    except (ValueError, AttributeError, z3.Z3Exception):
        return None


def input_pool(ctx, f):
    """Concrete inputs that satisfy the precondition: generated, or solved for when they are rare."""
    if f.name in ctx.pools:
        return ctx.pools[f.name]
    rng, want = random.Random(f.name), ctx.options.pool
    pool, seen = [], set()
    stream = generate(f, rng, constants_in(f) + [v for v in ctx.module.constants.values() if type(v) is int])
    for args in itertools.islice(stream, 6000 if f.requires else want * 3):
        k = repr(args)
        if k not in seen:
            seen.add(k)
            if ctx.runtime.valid(f, args):
                pool.append(args)
                if len(pool) >= want * (3 if f.requires else 1) or (len(pool) >= want and len(seen) > 900):
                    break
        if not f.params:
            break
    if len(pool) < 12 and f.requires:
        pool += solved_inputs(ctx, f, seen)
    if len(pool) > want:                                  # keep small ones and a varied rest
        pool.sort(key=size)
        pool = pool[:want // 3] + rng.sample(pool[want // 3:], want - want // 3)
        pool.sort(key=size)
    ctx.pools[f.name] = pool
    return pool


def solved_inputs(ctx, f, seen, tries=12):
    ex = Executor(ctx.theory, f)
    st = ex.start()
    out, blocked = [], []
    lens = [v.len for v in st.env.values() if isinstance(v, ListV)]
    for i in range(tries):
        r, m = solver.satisfiable([x.expr for x in st.pc] + blocked + [n <= 2 + i for n in lens], ex.uses, 800)
        if r != "yes":
            break
        args = inputs_from(m, ex, f)
        if args is None:
            break
        if repr(args) not in seen and ctx.runtime.valid(f, args):
            seen.add(repr(args))
            out.append(args)
        blocked.append(z3.Not(z3.And([same(st.env[p], a) for (p, _), a in zip(f.params, args)])))
    return out


def same(v, value):
    if isinstance(v, ListV):
        return z3.And([v.len == len(value)] + [v.at(z3.IntVal(i)) == x for i, x in enumerate(value)])
    return v == value


# ---------------------------------------------------------------- verification

def verify(ctx, f):
    t0 = time.time()
    result = Result(f.name, f.line, UNPROVED)
    try:
        _verify(ctx, f, result)
    except Unsupported as e:
        result.verdict, result.reason, result.line = UNSUPPORTED, e.message, e.line or f.line
    result.seconds = time.time() - t0
    return result


def _verify(ctx, f, result):
    opts, rt, timeout = ctx.options, ctx.runtime, ctx.options.timeout * 1000
    scout = Executor(ctx.theory, f).run()                # also rejects anything not modelled
    for name in sorted(scout.used_functions - {f.name}):
        if ctx.verdicts.get(name) != PROVED:
            result.assumes.append(name)

    # 1. Try to break it for real.
    pool = input_pool(ctx, f)
    result.tried = len(pool)
    endless = None
    for args in pool:
        status, _, _, v = rt.run(f, args)
        if status == "violation":
            return refute(ctx, f, result, args, v)
        if status == "fuel":
            endless = endless or args
    if not pool and f.requires:
        st = Executor(ctx.theory, f).start()
        if solver.satisfiable([x.expr for x in st.pc], scout.uses, timeout)[0] == "no":
            result.verdict = VACUOUS
            result.reason = "no input satisfies the precondition, so anything at all could be 'proved'"
            return
        result.warning = "no example input satisfying the precondition was found; check that one exists"

    # 2. Find invariants and loop measures.
    guesses, measures = find_facts(ctx, f, scout, pool, timeout)

    # 3. Prove every obligation.
    ex = execute(ctx, f, guesses, measures)
    failed, cores = [], []
    groups = {}
    for ob in ex.obligations:
        if ob.cand is not None:
            continue
        if ob.alt is not None:
            groups.setdefault((ob.alt[0], ob.alt[1]), []).append(ob)
            continue
        verdict, info = solver.prove(ob.facts, ob.goal, ex.uses, timeout)
        if verdict == "proved":
            cores.append(info)
        else:
            failed.append((ob, info))
    chosen = []
    for target in {k[0] for k in groups}:                # termination: one measure must work throughout
        attempts = []
        for (t, _), obs in sorted(groups.items(), key=lambda kv: str(kv[0])):
            if t != target:
                continue
            answers = []
            for o in obs:
                answers.append((o, *solver.prove(o.facts, o.goal, ex.uses, timeout / 3)))
                if answers[-1][1] != "proved":
                    break
            attempts.append(answers)
            if all(a[1] == "proved" for a in answers):
                cores += [a[2] for a in answers]
                chosen += obs
                break
        else:
            ob, _, info = next(a for a in attempts[0] if a[1] != "proved")
            failed.append((ob, info))
    checked = [o for o in ex.obligations if o.cand is None and o.alt is None] + chosen
    result.obligations = len(checked) + ex.obvious
    result.found_facts, needed_obs = relied_on(f, guesses, cores, ex, timeout)
    result.proof = ex

    if not failed:
        if result.assumes:
            result.reason = "the proof goes through, but only by trusting " + \
                            ", ".join(f"{n}()" for n in result.assumes) + ", which is not proved"
            return
        result.verdict = PROVED
        result.obligations += len(needed_obs)
        if opts.second_opinion:
            tally = {}
            for ob in checked + needed_obs:
                a = solver.second_opinion(ob, ex.uses, timeout)
                tally[a] = tally.get(a, 0) + 1
            result.agreement = tally
            if tally.get("disagrees"):
                result.verdict, result.reason = UNPROVED, "the two solvers disagree; do not trust this proof"
        return

    # 4. Not proved. Is there a real bug, or is the proof just stuck?
    hit = hunt(ctx, f, [m for _, m in failed if m is not None], timeout) if opts.hunt else None
    if hit:
        return refute(ctx, f, result, *hit)
    ob, model = failed[0]
    result.stuck = dict(kind=ob.kind, line=ob.line, text=ob.text, others=len(failed) - 1,
                        scene=describe(ob, model), endless=endless)
    result.reason = f"could not show: {ob.text}"


def execute(ctx, f, guesses, measures):
    ex = Executor(ctx.theory, f, guesses=guesses)
    ex.measures = measures
    ex.run()
    if ex.bad_guesses:            # a guess that made no sense somewhere: forget it everywhere
        guesses = {k: {i: g for i, g in d.items() if i not in ex.bad_guesses} for k, d in guesses.items()}
        return execute(ctx, f, guesses, measures)
    return ex


def find_facts(ctx, f, scout, pool, timeout):
    table, meas, nums = {}, {}, {}
    for k, spec in f.loops.items():
        if k in scout.heads:
            table[k] = infer.guesses(f, ctx.module, spec, scout.heads[k])
            nums[k] = infer.numbers(f, scout.heads[k])
            if isinstance(spec.node, ast.While) and not spec.decreases:
                meas[k] = infer.measures(spec, scout.heads[k])
    if not table:
        return {}, {}
    live, meas = infer.survivors(ctx.runtime, f, pool, table, meas, nums)
    guesses = {k: {(k, text): e for text, e in g.items()} for k, g in live.items()}
    # Houdini: drop guesses that cannot be proved from the remaining ones, until nothing changes.
    while any(guesses.values()):
        ex = execute(ctx, f, guesses, meas)
        lost, together = set(ex.bad_guesses), {}
        for ob in ex.obligations:
            if ob.cand is not None:
                together.setdefault(id(ob.facts[-1]) if ob.facts else 0, []).append(ob)
        for obs in together.values():
            obs = [o for o in obs if o.cand not in lost]
            while obs:
                verdict, info = solver.prove(obs[0].facts, z3.And([o.goal for o in obs]), ex.uses, timeout / 6, 2)
                if verdict == "proved":
                    break
                false = [o for o in obs if verdict == "refuted" and
                         z3.is_false(info.eval(o.goal, model_completion=True))]
                if not false:
                    false = [o for o in obs if solver.prove(o.facts, o.goal, ex.uses, timeout / 6, 2)[0] != "proved"]
                    lost |= {o.cand for o in false}
                    break
                lost |= {o.cand for o in false}
                obs = [o for o in obs if o not in false]
        if not lost:
            break
        guesses = {k: {i: g for i, g in d.items() if i not in lost} for k, d in guesses.items()}
    return guesses, meas


def relied_on(f, guesses, cores, ex, timeout):
    """Which guessed invariants does the finished proof actually use, directly or indirectly?"""
    need, todo, obs = set(), set().union(*cores) if cores else set(), []
    while todo:
        c = todo.pop()
        need.add(c)
        for ob in ex.obligations:
            if ob.cand == c:
                obs.append(ob)
                verdict, core = solver.prove(ob.facts, ob.goal, ex.uses, timeout)
                if verdict == "proved":
                    todo |= core - need
    facts = [FoundFact(f.loops[k].node.lineno, pretty(guesses[k][k, text])) for k, text in sorted(need)]
    return facts, obs


def refute(ctx, f, result, args, violation):
    args, violation = shrink(ctx.runtime, f, args, violation)
    result.verdict = REFUTED
    result.counterexample = Counterexample(args, violation.kind, violation.line, violation.what)
    result.reason = violation.what


def hunt(ctx, f, models, timeout):
    """Turn solver models into inputs and run them; then search all executions with few loop turns."""
    ex = Executor(ctx.theory, f)

    def attempt(model):
        args = inputs_from(model, ex, f)
        if args is None or not ctx.runtime.valid(f, args):
            return None
        status, _, _, v = ctx.runtime.run(f, args)
        return (args, v) if status == "violation" else None

    for m in models:
        hit = attempt(m)
        if hit:
            return hit
    deadline = time.time() + max(6.0, timeout / 1000)
    for depth in ((0, 1, 2, 3, 5, 8) if f.loops else (0,)):
        bounded = Executor(ctx.theory, f, unroll=depth)
        try:
            bounded.run()
        except Unsupported:
            break                                          # too many paths at this depth
        lens = [v.len for v in bounded.start().env.values() if isinstance(v, ListV)]
        for ob in bounded.obligations:
            if time.time() > deadline:
                return None
            base = [x.expr for x in ob.facts] + [z3.Not(ob.goal)]
            for extra in ([n <= depth + 3 for n in lens], []) if lens else ([],):
                answer, model = solver.satisfiable(base + extra, bounded.uses, 1500)
                if answer == "yes":
                    hit = attempt(model)
                    if hit:
                        return hit
                    break
    return None


def describe(ob, model):
    """The variable values at which the proof gets stuck."""
    if model is None:
        return {}
    out = {}
    for n, v in ob.scene.items():
        try:
            out[n] = concrete(model, v)
        except (ValueError, AttributeError, z3.Z3Exception):
            continue
    return out
