# Checked byte-class solver costs

These native Lean probes measure how the compiler classifies byte values on
a checked control-flow graph. The classifier maps the 256 byte values to
source exits, compresses adjacent accepted or rejected values into runs and
keeps the reject program counter where it is unique. The projected-key
solvers apply the same classification after a checked arithmetic operation.
Their cutoff can stop after nine membership changes because the emitter
admits at most four runs, including complemented classes.

| Study | Ordinary input and policies | Complete historical marks |
| --- | --- | ---: |
| `core-byte-classifier-regions` | Real JSON whitespace with scalar enumeration, expanded intervals and direct compression | 72 |
| `core-projected-byte-regions` | Real JSON digit scan with eager enumeration and one projected region | 48 |
| `core-projected-byte-cutoff` | Original periodic-mask scan with eager, region and cutoff policies | 84 |

```sh
./benchmarks/bench study core-byte-classifier-regions
./benchmarks/bench study core-projected-byte-regions -- --list-cases
./benchmarks/bench study core-projected-byte-cutoff -- --case cutoff-boundaries --check-only
./benchmarks/bench study core-byte-classifier-regions -- --full --artifacts /tmp/vive-classifier --report /tmp/vive-classifier.json
./benchmarks/bench study core-projected-byte-cutoff -- --history
```

The ordinary command loads and checks the source once in a native child.
Each role gets its own named Callgrind window at one and two repetitions.
The first window enables instrumentation after query construction. Each
subsequent window clears the counters before solving and dumps them before
printing its result. Keeping instrumentation active between windows avoids
retranslating the compiler. The difference between counts measures one
additional complete solve batch. `--all-cases` applies this short comparison to every original input.
For the periodic mask, the short comparison uses the exact `project_30`
procedure from the original 33-procedure matrix. `--check-only` exercises
the same admitted classes and results without profiling.

Full mode links the original native Lean entry and marker into the
ordinary compiler product using its recorded Lake compile/link arguments
and Clang 18. It restores the original one-process-per-observation schedule
in both orders. The classifier and region studies use 16 and 32 repetitions,
and the cutoff study uses four and eight. The input checks, graph loading,
query construction and printed diagnostics run outside the mark. Inside
the mark, the actor solves each selected query, compares the full class or
admission with its checked witness and accumulates its score.

The classifier actor is the actual `0ff2b3eb` source restored from public
`cea48e724`. The region and cutoff actors use `c2d60e78` and `10378034`
from the shared projected compiler source reconstruction. The six real
port source files come from public `ecc84913b5`. The synthetic fixtures retain
all 26 scalar-class forms, 33 projected-key forms and the original cutoff
boundaries. The frozen `b5df8260c` and `c6014b6e7` compilers implement
their own `BytePredicates` representation. The whole-compiler export
study uses the production source roots for that separate boundary.
[Projected compiler exports](../scoped_copy_observers/README.md)

Use a Lean 4.19.0 Linux x86-64 SDK with Clang 18, Valgrind and Git history.
`--core DIR` accepts the already-built historical compiler source tree for
that study, including its Lean objects and nativeC build traces. Set a
writable `--cache` to reuse the compiler and linked probes. Prepare the
ordinary child with `--prepare-only` and the original child with
`--full --prepare-only`.

[Original and freshly reissued counters](../../../results/2026-11-02-history/evidence/optimizer/predicate-solvers.md)
