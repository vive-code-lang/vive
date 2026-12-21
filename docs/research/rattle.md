# What to borrow from Rattle

Use an expectation independent of the compiler to test what a Surface program
means. Use Core evidence to explain what happens to the checked program.
Neither substitutes for the other. The [joint plan](../surface-core-plan.md#independent-source-and-exit-evidence)
orders these experiments without adding syntax or changing a supported profile.

## Compare a place with a shadowing parameter

From the repository root on Linux x86-64, use Python 3.11 or newer with the
candidate Vive compiler wheel installed in a virtual environment, plus Clang
and GCC on `PATH`. Record the wheel revision and both compiler versions.

```sh
python -B surface/tests/lexical_observations.py
```

The [probe](../../surface/tests/lexical_observations.py) gives a place a name
before a callback declares its parameter. The callback reads the place,
adds one, multiplies by 100 and adds the parameter value, 23. Renaming the
parameter from `extra` to `count` must not redirect the earlier alias. For
seed 6 the answer is 723. Reading the parameter twice gives 2423, which
also happens to be the right answer for seed 23. Keep both inputs.

The remaining cases expand a fragment inside a generated callback. The
callback receives the seed. Its first contribution is `100 * seed`; the
second contribution comes from the enclosing `item` (11) or `other` (13).
At seed 6 the answers must be 611 and 613 respectively. Compare explicit
arguments with `..`, both with and without an unused declaration under
`static if false`. Neither spelling nor an inactive declaration should
change which binding supplies a value. Seeds 11 and 13 expose different
collisions; don't replace the distinct-value inputs with them.

Inspect each JSON row for the expected value and separate Reference, Clang
and GCC results. Require all 40 rows to match and exit zero. A nonzero
exit with completed rows reports disagreement; a compiler or execution
failure interrupts the experiment and is not a successful comparison. The
probe creates its sources and libraries in a temporary directory and removes
them on exit. This is a public regression control, not an authoring task,
proof of the parser or measurement of defect prevalence.

### Baseline observation

On the [D521 wheel](https://github.com/vive-code-lang/vive/commit/20134e092b5cbfcc20bdda48b3133e3ea3b90ce2)
(Linux x86-64, Python 3.12, Clang 18.1.8 and GCC 14.2.1 at `-O2`),
the [original eight-row probe](https://github.com/vive-code-lang/vive/blob/682582a9ff/surface/tests/lexical_observations.py)
exited **1**. All three paths returned 123, 723, 2423 and 4223
for `extra` in seed order 0, 6, 23 and 41. For `count` all three returned
2423 every time. Only the equal-value control matched. These are three
disagreements in one example, not three independent compiler defects.
Rerun unchanged on the proposed successor; do not accept the old values
as new expectations.

## Retarget a package without changing its answer

With the same SDK active and `vive` on `PATH`, run this from the repository root:

```sh
python -B surface/tests/editing/package_replay.py
```

The [package control](../../surface/tests/editing/package_replay.py) keeps
the buyer unchanged. A relay switches between two prices that are initially
equal. Editing the old price must leave the answer at 8. Editing the selected
price must change it to 31. A missing export must then report `S_IMPORT`
instead of reusing the last success. Repair selects the original price for
10, and undo restores 8.

Require one test and `OK`. Each step compares the same source tree with a
reused cache and an empty cache against independent expectations, including
the error exit and diagnostic. All temporary packages and caches are removed
on exit. This checks visible behavior, not whether a particular worker was
recompiled, how long it took or whether the binaries match.

## Why these experiments

The following are source observations at the linked research revision, not a
reproduction of Rattle's bootstrap, proofs or performance results.

| Mechanism | Vive decision and limit |
| --- | --- |
| [Reference elaboration](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/reference/README.md) | Start with independent examples, not a second production parser. A graph interpreter and native compiler can share the same incorrect source binding. |
| [Proof obligations](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/proving/proof-terms/README.md) and [AnTT acceptance](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/antt/docs/what-accepted-says.md) | Extend [coverage](../../core/design/checked-declarations.md#check-proof-coverage) with the smallest missing fact and exact claim under review. Keep Lean replay; a cached proof alone does not bind that claim to today's source. |
| [Cancellation](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/cancel/src/main.rt) and [partial output](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/tests/programs/cat/specs/Lib.antt) | Compare state, not just status. A staged update can preserve the original while an eager edit exposes a prefix. Bytes sent plus bytes pending should reproduce the input, but equal bytes cannot distinguish repeated operations. Check transfer identity separately. |
| [Clean builds](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/engine/specs/Build.antt) | Check observable agreement after edits and undo. Do not equate a valid clean result with unique output bytes or minimal recomputation. |
| [Specialization](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/passes/quick-specialize/README.md) and [refinement](https://github.com/anthropics/rattle/blob/3237c1496bb7566637d2bacf51c67d8c984d4e56/rattle/compiler/backend/refinement/README.md) | Measure analysis cost and final deployment separately from source tokens. Keep runtime type tables and target-specific assumptions out of the default path. State the exact host and foreign-code boundary of any later native claim. |
