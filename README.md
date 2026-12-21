# Formaly

**Proves Python functions correct for every possible input, then questions its own proof.**

You write what a function promises. Formaly either proves that the promise holds for *all* inputs, or shows you an
input that breaks it. When it succeeds, it goes one step further and asks whether the promise was worth proving.

```python
from formaly import *

@requires("len(xs) > 0")
@ensures("all(result >= x for x in xs)")
def maximum(xs: list[int]) -> int:
    best = xs[0]
    for x in xs:
        if x > best:
            best = x
    return best
```

```text
PROVED      maximum  (line 5, 0.1s)
  Holds for every input. 5 obligations proved.
  Loop invariants found automatically:
    line 7: all(best >= k for k in xs[:pos(x)])
  Contract: leaves room for wrong answers.
    maximum([7, 1, 14]) gives 14, but 15 would be accepted too
```

The code is correct and the proof is real, but the contract forgot to say that the maximum must *come from the
list*. Most verifiers stop at "proved". Formaly shows you the hole.

**Contents:**
[Why](#why) ·
[Install](#install) ·
[Tutorial](#tutorial) ·
[Loops](#loops) ·
[Recursion](#recursion-and-functions-inside-contracts) ·
[Contract reference](#contract-reference) ·
[Supported Python](#supported-python) ·
[Verdicts and command line](#verdicts-and-command-line) ·
[The audit](#the-audit) ·
[How it works](#how-it-works) ·
[Why believe it](#why-believe-it) ·
[Limits](#what-a-proof-does-not-cover) ·
[When it gets stuck](#when-it-gets-stuck) ·
[Development](#development) ·
[Related work](#related-work) ·
[Glossary](#glossary) ·
[License](#license)

## Why

A test checks the inputs you thought of. A proof covers all of them, including the ones nobody thought of.

But a proof has a weakness of its own: it only shows that the code matches the *contract*. A contract that says too
little is easy to satisfy, and the green "proved" then hides a problem instead of finding one. That matters even more
when the code, the contract, or both were generated.

Formaly is built around five ideas:

1. **No unconfirmed bug reports.** A failing input is shown only after the function was run on it in real Python and
   really failed. If the solver is stuck but nothing fails, the verdict is `UNPROVED`, never `REFUTED`.
2. **The contract is a suspect too.** After a proof, an [audit](#the-audit) looks for wrong answers the contract would
   accept, broken versions of your code that would also pass, preconditions nobody needs, and code that can never run.
3. **Loop invariants are mostly found for you.** They are the hard part of verification by hand.
4. **Refuse rather than guess.** Python that is not modelled exactly gives `UNSUPPORTED` with a line number.
5. **Check the checker.** The test suite [attacks Formaly itself](#why-believe-it).

## Install

Needs Python 3.10 or newer.

```
git clone https://github.com/SorinAlexB/formaly.git
cd formaly
pip install .                       # installs the z3-solver package as well
pip install ".[second-opinion]"     # optional: also installs cvc5, a second solver
```

Then try the examples:

```
formaly examples/basics.py          # proofs with almost no annotations
formaly examples/loops.py           # harder loops, and one that nobody can prove
formaly examples/sorting.py         # a full proof of selection sort
formaly examples/buggy.py           # four functions that look fine and are not
formaly examples/weak_contracts.py  # proved, but the contracts have problems
```

`python -m formaly file.py` works too.

## Tutorial

**1. State a promise.** `@requires` is what the caller must guarantee. `@ensures` is what the function promises, with
`result` standing for the return value.

```python
from formaly import *

@requires("0 <= amount")
@ensures("result >= 0")
def withdraw(balance: int, amount: int) -> int:
    return balance - amount
```

```text
REFUTED     withdraw  (line 5, 0.0s)
  Fails on withdraw(0, 1)   (confirmed by running it)
  line 4: returned -1, breaking the promise: result >= 0
```

A real input that breaks the promise: nothing stops you from withdrawing more than you have.

**2. Fix it.** Require enough balance:

```python
from formaly import *

@requires("0 <= amount <= balance")
@ensures("result >= 0")
def withdraw(balance: int, amount: int) -> int:
    return balance - amount
```

```text
PROVED      withdraw  (line 5, 0.0s)
  Holds for every input. 1 obligation proved.
  Contract: leaves room for wrong answers.
    withdraw(3, 2) gives 1, but 2 would be accepted too
    This change to line 6 would also be PROVED:
      - return balance - amount
      + return balance + amount
      withdraw(3, 2) would then give 5 instead of 1
```

Proved, but look at the audit. "The result is not negative" would also be satisfied by a bank that *adds* the amount.

**3. Say what you mean:**

```python
from formaly import *

@requires("0 <= amount <= balance")
@ensures("result >= 0")
@ensures("result == balance - amount")
def withdraw(balance: int, amount: int) -> int:
    return balance - amount
```

```text
PROVED      withdraw  (line 6, 0.0s)
  Holds for every input. 2 obligations proved.
  Contract: complete. Each input has exactly one acceptable answer (also proved).
```

`Contract: complete` is itself a proved statement: each input has exactly one acceptable answer, so no wrong program
can satisfy this contract.

Contracts are strings and the decorators do nothing at run time, so they cost nothing in production. Importing
`formaly` in your code does not load the solver; only the checker does.

## Loops

To prove something about a loop, you need a fact that is true every time around: an *invariant*. Formaly looks for
these itself. Here is multiplication by doubling and halving, with no hints at all:

```python
from formaly import *

@requires("n >= 0")
@ensures("result == a * n")
def times(a: int, n: int) -> int:
    total = 0
    while n > 0:
        if n % 2 == 1:
            total += a
        a += a
        n //= 2
    return total
```

```text
PROVED      times  (line 5, 0.1s)
  Holds for every input. 15 obligations proved.
  Loop invariants found automatically:
    line 7: n <= old(n)
    line 7: n >= 0
    line 7: total + a * n == old(a) * old(n)
  Contract: complete. Each input has exactly one acceptable answer (also proved).
```

`total + a * n == old(a) * old(n)` is the reason this algorithm works, and Formaly discovered it.

When it cannot find a fact, it tells you where the proof is stuck. This is binary search without hints:

```python
from formaly import *

@requires("all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs)))")
@ensures("implies(result == -1, t not in xs)")
@ensures("implies(result != -1, 0 <= result < len(xs) and xs[result] == t)")
def search(xs: list[int], t: int) -> int:
    lo, hi = 0, len(xs)
    while lo < hi:
        mid = (lo + hi) // 2
        if xs[mid] < t:
            lo = mid + 1
        elif xs[mid] > t:
            hi = mid
        else:
            return mid
    return -1
```

It reports `UNPROVED`, stuck on `implies(result == -1, t not in xs)`: it does not know that the part of the list already
ruled out cannot contain `t`. Say so in the first lines of the loop, and it proves:

```python
from formaly import *

@requires("all(xs[i] <= xs[j] for i in range(len(xs)) for j in range(i, len(xs)))")
@ensures("implies(result == -1, t not in xs)")
@ensures("implies(result != -1, 0 <= result < len(xs) and xs[result] == t)")
@loose("with duplicates, any matching position will do")
def search(xs: list[int], t: int) -> int:
    lo, hi = 0, len(xs)
    while lo < hi:
        invariant("all(xs[k] < t for k in range(lo))")
        invariant("all(xs[k] > t for k in range(hi, len(xs)))")
        mid = (lo + hi) // 2
        if xs[mid] < t:
            lo = mid + 1
        elif xs[mid] > t:
            hi = mid
        else:
            return mid
    return -1
```

```text
PROVED      search  (line 7, 0.1s)
  Holds for every input. 31 obligations proved.
  Loop invariants found automatically:
    line 9: hi <= len(xs)
    line 9: lo >= 0
  Contract: leaves room for wrong answers. Acknowledged: with duplicates, any matching position will do
    search([0, 0, 0], 0) gives 1, but 2 would be accepted too
```

Your invariants are proved, not trusted. A false one is reported as false, with an input that shows it.

**Termination** is part of every proof. `for` loops always end. For `while`, Formaly looks for a number that shrinks on
every turn and never goes below zero; if it finds none, supply one with `decreases("hi - lo")`.

## Recursion and functions inside contracts

A checked function can serve as the definition of what another one should compute:

```python
from formaly import *

@requires("n >= 0")
@ensures("result >= 1")
@loose("used as a definition below")
def factorial(n: int) -> int:
    if n == 0:
        return 1
    return n * factorial(n - 1)

@requires("n >= 0")
@ensures("result == factorial(n)")
def fast_factorial(n: int) -> int:
    acc = 1
    for i in range(1, n + 1):
        invariant("acc == factorial(i - 1)")
        acc *= i
    return acc
```

```text
PROVED      factorial  (line 6, 0.0s)
  Holds for every input. 4 obligations proved.
  Contract: leaves room for wrong answers. Acknowledged: used as a definition below
    factorial(2) gives 2, but 3 would be accepted too
    This change to line 9 would also be PROVED:
      - return n * factorial(n - 1)
      + return n + factorial(n - 1)
      factorial(2) would then give 4 instead of 2

PROVED      fast_factorial  (line 13, 0.4s)
  Holds for every input. 6 obligations proved.
  Contract: complete. Each input has exactly one acceptable answer (also proved).
```

Two rules to know:

- **Code sees a function through its contract.** A caller may rely only on what `@ensures` says, not on how the body
  happens to work. This keeps proofs small, and changing a body never silently breaks a caller's proof.
- **Contracts see through to the body**, if the function is proved, changes nothing, and has no loops. That is what makes
  `factorial` usable as a definition above. Other functions without side effects can be used in contracts too, but only
  their promises count.

If a proof relies on a function that is not itself proved, the verdict is `UNPROVED` and names that function.

## Contract reference

| Write | Meaning |
|---|---|
| `@requires("n >= 0")` | what callers must guarantee |
| `@ensures("result * 2 == n")` | what the function promises |
| `@verify` | no promise, only: never crashes and always finishes |
| `invariant("0 <= i <= n")` | first lines of a loop body: true each time the loop is about to test its condition |
| `decreases("n - i")` | what shrinks: a decorator for recursion, or a first line in a `while` body. `"a, b"` compares `a` first, then `b` |
| `@loose("any match will do")` | several answers are fine, so `--strict` should not complain |

Several `@requires`, `@ensures` or `invariant` lines are combined with "and". Inside the strings you can use ordinary
Python expressions, and also:

| Expression | Meaning |
|---|---|
| `result` | the return value (in `@ensures`); `result[0]`, `result[1]` for tuples |
| `old(e)` | the value of `e` when the function was called |
| `implies(a, b)` | if `a` then `b`; `b` is not evaluated when `a` is false |
| `all(... for ...)`, `any(... for ...)` | over `range`, a list, a slice or `enumerate`, with several `for`s and `if`s |
| `permutation(xs, ys)` | the same elements, each the same number of times |
| `sum(xs)`, `xs.count(v)`, `x in xs`, `xs == ys` | as in Python; slices work: `sum(xs[:i])` |
| `pos(x)` | in `for x in xs`: the position the loop is about to handle |

In `@ensures`, a number parameter means the value that was *passed in*, even if the body reassigned it. A list parameter
means its *final* contents; use `old(xs)` for the original. In an `invariant`, every name means its current value, and a
`for` loop's index means the next one to be handled.

Contracts are checked as well. One that can crash, such as `@requires("xs[5] > 0")` on a short list, is an error and not
silently true.

## Supported Python

- **Types:** `int`, `bool`, `list[int]`, `list[bool]`, and `tuple[...]` as a result. Parameters need annotations.
- **Statements:** assignment (also `+=`, tuple swaps), `if`, `while`, `for` over `range`, a list or `enumerate`,
  `break`, `continue`, `return`, `assert`, `raise`, `pass`.
- **Expressions:** `+ - * // %`, powers with a small constant exponent, comparisons, `and`/`or`/`not`, `a if c else b`,
  indexing, slices without a step, list literals, `[0] * n`, list `+`, `[f(x) for x in xs]`.
- **Calls:** `len`, `abs`, `min` and `max` of several numbers, `sum`, `int`, `bool`, `list`, `.append`, `.pop()`,
  `.copy()`, `.count`, and any other checked function in the same file, including recursion.
- **Module constants** that are assigned once, such as `LIMIT = 10`.

Not supported: floats and `/`, strings, dicts, sets, classes and methods, exceptions as control flow, `print` and other
side effects, nested functions, generators, `global`, mutual recursion, functions from other modules. Using one of these
gives `UNSUPPORTED`, never a guess. Functions without a contract are listed as "not checked".

Three choices may surprise you:

- **Computed negative indices count as bugs.** `xs[i - 1]` with `i == 0` silently reads the *last* element in Python.
  Writing `xs[-1]` literally is fine.
- **A list may have only one name.** After `ys = xs`, changing one changes both, which this kind of proof does not track,
  so it is refused. Write `ys = xs[:]`.
- **`assert` and `raise` are obligations.** An `assert` must be proved to hold; a `raise` must be proved unreachable.

## Verdicts and command line

| Verdict | Meaning |
|---|---|
| `PROVED` | holds for every input of the annotated types, never crashes, always finishes |
| `REFUTED` | here is an input that really fails |
| `UNPROVED` | neither: shows the exact claim, and where possible the situation, the proof is stuck on |
| `VACUOUS` | no input satisfies the precondition, so a proof would mean nothing |
| `UNSUPPORTED` | uses something that Formaly does not model exactly |

```
formaly [options] file.py [more.py ...]
```

| Option | Effect |
|---|---|
| `-f NAME`, `--function` | check only this function (and prove what it relies on) |
| `--strict` | also fail on weak contracts that are not marked `@loose` |
| `--no-audit` | skip the contract audit |
| `--second-opinion` | also put every solver query to cvc5 |
| `--timeout SECONDS` | limit per solver query, 6 by default |
| `--json` | machine-readable output |

Exit code 0 means everything was proved, 1 means something was not, and 2 means a file could not be read. For continuous
integration: `formaly --strict path/to/file.py`.

Formaly reads your file without importing it. To confirm bugs it runs only the functions that have contracts, never the
rest of the module.

## The audit

After `PROVED`, Formaly tries to discredit the contract:

| Finding | What it means | How it is established |
|---|---|---|
| **complete** | every input has exactly one acceptable answer | proved |
| **a wrong answer would be accepted** | the contract does not pin the result down | checked by evaluating the contract on that answer |
| **this change would also be PROVED** | a bug in your code that this contract cannot see | the change is run to show a different result, and then really proved |
| **can never run** | a line no valid input reaches | proved |
| **not needed** | a precondition the proof works without | proved again without it |

A gap is not always a mistake. If any matching position is fine, say so with `@loose("...")`.

If the output says `no gap found, though not proved complete`, it means exactly that and no more.

## How it works

```mermaid
flowchart TD
    A[Python file] --> B[Read functions and contracts]
    B -->|not modelled exactly| U[UNSUPPORTED]
    B --> C[Run on many small inputs in CPython]
    C -->|a contract breaks| R[Shrink the input: REFUTED]
    C --> D[Guess loop invariants and test them on those runs]
    D --> E[Turn code and contract into logical formulas]
    E --> F[Z3: can any formula be false?]
    F -->|no| P[PROVED] --> G[Audit the contract]
    F -->|maybe| H[Search for a real failing input]
    H -->|found, and it fails in CPython| R
    H -->|none| N[UNPROVED: show where it is stuck]
```

**From code to formulas.** Formaly runs the function on *unknown* inputs, following both sides of every `if`. Each thing
that could go wrong becomes a claim, called an obligation: this index is in range, this divisor is not zero, this
precondition holds at the call, this promise holds at the `return`. For

```python
@requires("len(xs) > 0")
@ensures("result >= xs[0]")
def f(xs: list[int]) -> int:
    if xs[0] > 0:
        return xs[0]
    return 0
```

the second `return` yields "if `len(xs) > 0` and not `xs[0] > 0`, then `0 >= xs[0]`". The solver Z3 is asked for values
that make a claim false. If none can exist, the claim holds for every input, however large.

**Loops** cannot be unrolled forever, so a loop is replaced by its invariant: show it holds at the start, show that one
turn starting from *any* state where it holds makes it hold again, and then only the invariant is known afterwards.

**Finding invariants** takes three steps:

1. *Guess.* Turn the postcondition into a statement about the part already done ("`best` is at least everything in `xs`"
   becomes "... in `xs[:i]`"). Compare variables with each other. Record the numbers at each turn and solve, with exact
   linear algebra, for the equations they all satisfy, products included.
2. *Test.* Drop every guess that is ever false while running the function.
3. *Prove.* Drop every guess that cannot be proved from the others, until the rest support each other (an algorithm known
   as Houdini).

Only proved guesses are used, so a bad guess can cost you a proof but can never create a false one.

**Finding bugs.** Generated inputs come first. If the proof fails later, the solver's own suggestion is tried, and then
every path with a limited number of loop turns. This finds failures that random testing would practically never hit: in
`examples/buggy.py`, `share` is wrong only when the total is 41152263, and Formaly works that number out.

**Python details that are easy to get wrong** and are modelled as Python does them: integers never overflow; `//` and `%`
round toward minus infinity, also for negative divisors; slices clamp to the list; `and`, `or` and chained comparisons
stop early; `range` bounds are evaluated once; parameters keep their entry value in `@ensures`.

## Why believe it

A verifier has one unforgivable error: saying `PROVED` about something false. The test suite is aimed at that:

- **Random programs.** The formulas must agree with CPython on the result, the final list and every crash.
- **Random claims about random programs.** With the bug finder nearly switched off, whatever is still proved is attacked
  with hundreds of inputs. Two runs of 1,400 claims (`FORMALY_SEED=31337`, `FORMALY_FUZZ=700`) proved 353 and 352 of
  them, and none of those was false. (The count varies a little because solver queries have a time limit.)
- **Mutants.** Small bugs are planted in known-good functions; none may be proved and then misbehave.
- **Classic tricks.** Circular recursion, `invariant("False")`, `from evil import max`, a local name hiding a function,
  and more.
- **Sabotage.** `python tests/sabotage.py` plants 12 soundness bugs in copies of *Formaly* and checks that the tests notice
  each one. When it was first run they missed two, and tests were added until all 12 were caught.
- **A second solver.** `--second-opinion` puts the same questions to cvc5, a separate codebase.
- **No unproved axioms.** The two facts about `sum` and `count` that the solver is given are proved by induction in
  `tests/test_trust.py`.

This is strong evidence, not a proof. The translation from Python to formulas is not itself formally verified, and
Z3 is trusted.

## What a proof does not cover

- Running out of memory or time, and Python's recursion limit. A proved recursive function can still raise
  `RecursionError` on a large input.
- Callers that ignore the annotations or the precondition, or that pass the *same list* twice to a function that changes
  it. (Calls inside the checked file are checked for this.)
- Functions or constants replaced from outside while the program runs.
- Whether the contract is what you *wanted*. The audit helps, but only you know that.

## When it gets stuck

`UNPROVED` is not an accusation. It means the solver needs help, or that there is a bug nobody has found yet.

| It says | Try |
|---|---|
| Stuck on a promise or an index, with a situation that cannot really happen | add an `invariant` that rules the situation out |
| Stuck on an invariant "is kept by every iteration" | it is probably true but too weak alone; add the missing companion fact |
| Stuck on "shrinks on every iteration" or "this loop always ends" | add `decreases("...")` |
| True, but the solver gives up | put an `assert` halfway as a stepping stone, or raise `--timeout` |
| The called function "does" it, but the caller cannot prove it | add the missing promise to the called function |

Products of unknowns, and lists described through `sum` or `count`, are where solvers most often give up. And some things
are simply out of reach: `examples/loops.py` contains the Collatz loop. Nobody knows whether it always ends, and Formaly
correctly answers `UNPROVED`.

## Development

```
pip install -e ".[test]"
pytest                                                            # a few minutes; most of it is fuzzing
FORMALY_FUZZ=2000 FORMALY_SEED=7 pytest tests/test_trust.py       # fuzz longer, on other programs
python tests/sabotage.py                                          # do the tests notice planted bugs?
```

| File | Job |
|---|---|
| `formaly/contracts.py` | what your code imports; everything in it does nothing at run time |
| `formaly/language.py` | reads functions and contracts, refuses what cannot be modelled |
| `formaly/symbolic.py` | turns code into formulas; the part that must be right |
| `formaly/solver.py` | asks Z3, and cvc5 on request |
| `formaly/infer.py` | guesses loop invariants and measures |
| `formaly/runtime.py` | runs functions in CPython with every contract switched on, and shrinks failing inputs |
| `formaly/audit.py` | questions the contract after a proof |
| `formaly/prover.py` | runs the whole process |
| `formaly/cli.py` | the command line |

To support more of Python, start in `formaly/symbolic.py` and `formaly/runtime.py`, and extend the program generator `Gen`
in `tests/test_trust.py` so the fuzzer covers it. `tests/test_readme.py` runs the examples on this page and compares the
output, so they stay true.

## Related work

- [CrossHair](https://github.com/pschanely/CrossHair) looks for counterexamples in much more of Python, but generally
  does not prove that there are none.
- [Nagini](https://link.springer.com/10.1007/978-3-319-96145-3_33) proves properties of statically typed Python, including
  concurrent programs, with annotations written by hand.
- Questioning the contract by changing the program comes from work on formal specifications:
  [IronSpec](https://par.nsf.gov/servlets/purl/10550356) and, for the Dafny language,
  [MutDafny](https://arxiv.org/abs/2511.15403).

## Glossary

- **Contract:** what a function requires and what it promises.
- **Precondition / postcondition:** the `@requires` and the `@ensures` part.
- **Invariant:** a fact that is true every time a loop starts a new turn.
- **Measure:** a number that shrinks every turn and never goes below zero, so the loop must end.
- **Obligation:** one claim that must hold for the whole proof to hold.
- **Solver:** a program (here Z3) that decides whether a formula can be false.
- **Counterexample:** an input for which a promise is broken.
- **Sound:** never says `PROVED` about something false.

## License

[MIT](LICENSE)
