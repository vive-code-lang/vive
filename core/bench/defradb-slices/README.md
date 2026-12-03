# A scoped mutable slice in DefraDB

DefraDB's K-means implementation lends each worker an exclusive part of an
output slice. The visitor reads the shared samples and centroids, chooses the
nearest centroid, and writes its index into one slot. This pilot replaces
`for_each_parallel` in the [pinned Rust module](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/index/vector/quantize/kmeans.rs#L227).
The original dot product, tie rule, centroid update order and training code
run on both sides of the comparison.

The [Core primitive](../../Vive/ScopedTraversal.lean) admits a mutable root.
It proves that splitting at a chunk boundary gives two disjoint writable
loans, that a visitor's index still names its original cell, and that every
completed traversal visits each index exactly once. This covers interleavings
of either subtree and serial recovery when a worker cannot start.

The [Rust emitter](Emit.lean) takes the admitted
plan. It uses safe Rust slices and scoped threads. Inputs below 4,096 elements
run on the caller before consulting the OS for a thread count. Larger inputs
split into contiguous ranges. If a spawn is refused, the caller visits the
whole affected range. The iterator passes the index and a short-lived
`&mut T` to a statically dispatched visitor. No per-element lock, ownership
tag or heap allocation is emitted by this traversal.

The primitive is callable from Lean Core. The ordinary `.vive` frontend does
not yet produce it. The proof concerns logical cells in a live exclusive
slice. Rust checks the reference lifetime and the `Send` and `Sync` bounds.
The Rust renderer and scoped-thread implementation remain trusted. Arbitrary
visitor side effects can depend on schedule, and a panic can prevent
completion.

## Check the visitor

Run from `core/` with the [pinned Lean toolchain](../../README.md#try-it). On Linux, the local geometry and spawn-refusal checks need Rust and a C compiler. The first command builds the module imported by the emitter.

```sh
lake build Vive.ScopedTraversal
lake env lean --run bench/defradb-slices/Emit.lean
python3 bench/defradb-slices/check.py
```

## Compare word updates and K-means assignment

The word-update control uses a C++ compiler and targets x86-64-v3. For the assignment comparison, set `DEFRADB_REPO` to an absolute path to an isolated checkout containing the [pinned Rust revision](https://github.com/sourcenetwork/defradb.rs/tree/76e33a06a85d4e5108a59f2aac92070df70e51de). From `core/`, save both reports in a fresh directory.

```sh
out=$(mktemp -d)
python3 bench/defradb-slices/cost.py --output "$out/word-cost.json"
python3 bench/defradb-slices/integration.py --rust-repo "$DEFRADB_REPO" \
    --bench --upstream-cases --output "$out/kmeans.json"
```

The integration runner exports
that revision to a temporary directory and uses its locked dependencies and
Rust toolchain. It compiles the original, substituted and cutoff-first Rust
modules into one release binary linked to the actual `defra-core` crate.
`--upstream-cases` runs the pinned K-means test module and its corpus fixture
against the substitution in isolation. Use `--db-tests` to build the `db`
crate and run its vector test target. `--cpus` selects the Linux CPUs
available to the benchmark.

Correctness checks use an independent nearest-centroid oracle, tie cases,
an uneven final chunk and lengths on both sides of 4,096. Complete fits
compare centroid bits, iteration count and inertia. A separate Linux test
forces refusal at the root and after one worker has started, and checks all
8,195 callback indices in each run. Two negative Rust clients exercise a
visitor that retains its element reference and one that captures a non-shareable
`Rc`.

## Measurements

On a Linux Xeon Platinum 8573C, the short-input improvement came chiefly
from checking the cutoff before asking the OS for a worker count. The
control changes only that decision in the upstream Rust helper. All three
implementations ran the complete original assignment routine, including
norm allocation, distance arithmetic and any worker startup/join.

| Points | Available CPUs | Pinned Rust (µs) | Rust, cutoff first (µs) | Vive traversal (µs) |
| ---: | ---: | ---: | ---: | ---: |
| 256 | 1 | 19.69 | 8.05 | 7.43 |
| 4,095 | 1 | 246.97 | 237.64 | 206.93 |
| 4,096 | 4 | 184.27 | 179.50 | 196.60 |
| 4,097 | 4 | 188.40 | 180.34 | 195.99 |
| 16,385 | 4 | 535.14 | 535.47 | 502.59 |

Each entry is the median of six elapsed times divided by 32 complete calls.
The three implementations ran in all six orders on CPU 80 or CPUs
80/82/84/86. Data preparation was outside the timed region. The parallel
comparison varied across runs. At 4,096 points, the median paired Vive/Rust
time ratios were 1.003 and 0.844 in the two-way runs and 1.032 in the
three-way run. These timings concern assignment on these inputs. They do
not measure query throughput or full database latency. The Rust workspace
used its release profile and compiler 1.99.1 with default target flags.
[All assignment samples](results/assign.tsv).

The separate word-update control compares the generated traversal with
direct Rust and C++ loops, built at `-O3` for x86-64-v3 and timed on CPU 20.
At 16 words the medians were 4.66, 3.77 and 3.62 ns per call respectively.
At 4,095 words they were 649.60, 650.24 and 649.48 ns. The Vive fast path
has one cutoff branch and a vector loop with no per-slot call. The entry
symbols were 514, 400 and 230 bytes respectively, excluding callees.
This test used rustc 1.95.0 and clang++ 18.1.3.
[All word-update samples](results/word-update.tsv).

On both affinity sets, the 24 assignments agreed with the independent
oracle, eight traversal lengths visited each slot exactly once, and three
complete fits agreed bit for bit. All eight unchanged upstream K-means
tests passed in the isolated module build. The full `db` test binary
could not build from the locked dependencies here. The registry lacked
`cranelift-assembler-x64-meta 0.136.4` for the default build and
`noq-proto 1.4.0` for the native-only build.
