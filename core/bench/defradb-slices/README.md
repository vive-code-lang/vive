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

The [Rust emitter](../../Vive/ScopedTraversalRust.lean) takes the admitted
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

Run from `core/` with its pinned Lean toolchain. The fault and cost runners
use Linux, Rust and a C/C++ compiler. The cost runner targets x86-64-v3.

```sh
lake build
lake env lean --run bench/defradb-slices/Emit.lean
python3 bench/defradb-slices/check.py
python3 bench/defradb-slices/cost.py --output word-cost.json
python3 bench/defradb-slices/integration.py --rust-repo "$DEFRADB_REPO" \
    --bench --db-tests --output kmeans.json
```

`DEFRADB_REPO` is a Git checkout containing the pin above. The runner exports
that revision to a temporary directory and uses its locked dependencies and
Rust toolchain. It compiles the complete original and substituted K-means
modules into one release binary linked to the actual `defra-core` crate.
`--db-tests` additionally replaces the helper in the `db` crate and runs its
upstream K-means vector tests. `--cpus` selects the Linux CPUs available to
the benchmark.

Correctness checks use an independent nearest-centroid oracle, tie cases,
an uneven final chunk and lengths on both sides of 4,096. Complete fits
compare centroid bits, iteration count and inertia. A separate Linux test
forces refusal at the root and after one worker has started, and checks all
8,195 callback indices in each run. Two negative Rust clients exercise a
visitor that retains its element reference and one that captures a non-shareable
`Rc`.
