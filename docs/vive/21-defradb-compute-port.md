# A larger DefraDB port: complete K-means training

This proposal defined one K-means call covering seeding, assignment, centroid updates, recovery of empty clusters and final inertia. It proposed compiling the resident-sample algorithm as a separate Rust library with a non-inlined entry point. For the narrower experiment that ran in the Rust caller, see the [scoped traversal pilot](../../core/bench/defradb-slices/README.md). The [port guide](https://github.com/vive-code-lang/defradb) lists the database operations with runnable integrations.

The source inspected here is DefraDB Rust revision
`76e33a06a85d4e5108a59f2aac92070df70e51de`. Links below refer to that revision.

## Why this boundary

[`quantize/kmeans.rs`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/index/vector/quantize/kmeans.rs)
contains 360 lines. Its public `train` takes an
existing flat `&[f32]`, dimensions, cluster count, iteration limit and seed,
and returns owned centroids and fit statistics. Its computation grows with
points, centroids, dimensions and iterations. The boundary needs no name map,
per-element callback, serialization or copy of the sample.

The existing [scoped traversal pilot](../../core/bench/defradb-slices/README.md)
replaces the worker traversal underneath Rust's assignment routine. It leaves
the floating-point algorithm in Rust. The proposed port moves that entire
algorithm into ordinary Vive source, including the small deterministic RNG
and distance helpers. Its internal calls can inline within the generated
library without relying on the calling database to inline its public entry.

| Candidate | Boundary and dependencies | Decision |
| --- | --- | --- |
| Complete K-means training | Borrow one resident sample; produce owned centroids and scalar fit statistics. Local numeric loops, scratch storage and scoped workers. | First port. Large enough to amortize a normal call and already used by both IVF engines. |
| Product quantizer | Builds codebooks using repeated K-means fits; also has encoding, decoding and query-distance tables. | Next expansion. Reuse the training implementation, then move complete numerical operations together. |
| HNSW search | Repeated asynchronous node/edge reads, admission policy, heaps and store errors. | Later. A numerical leaf would leave callbacks in the hot loop; the whole search requires a much larger storage/effect boundary. |
| Complete document merge/decode/encode | Existing encoded byte inputs and one owned byte output; requires typed values, maps and full CBOR validation. | Strong non-vector alternative. Larger value/codec prerequisites than training. |

DefraDB's integration owner proposes `ProductQuantizer::distance_table` as a
smaller first numeric milestone: it builds all `m * 256` distances in one
call, doing approximately `256 * dimensions` coordinate work. It has actual
IVF-PQ and DiskANN callers. That is a useful way to validate floating-point
lowering and owned output before the whole trainer, not the end of the
larger-component port. Its short-query zeros, missing-centroid infinities
and `f64` accumulation followed by `f32` narrowing must remain intact.

For a non-vector port, the document arm of
[`DefraMergeOperator::full_merge`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/storage/src/backends/regolith/merge/mod.rs)
is preferable to an isolated codec primitive. It already receives encoded
base/operand bytes and encloses validation, decode, ordered application and
encode. Include document `partial_merge` and `touches` in that component;
preserve priority/tombstone rules and float-counter order. An actual regolith
put/merge/get benchmark must include those costs. Materialized document
sorting is also substantial, but requires direct borrowing of nested JSON
values; pre-extracted sort keys would hide part of the work. LIKE matching
is easier to bring up, but the existing short-string workload gives little
work over which to spread a call.

The relevant production callers are
[`ivf/train.rs::fit_centroids`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/index/vector/engine/ivf/train.rs),
[`IvfFlat::build`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/index/vector/engine/ivf/flat/build.rs)
and [`IvfPq::build`](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/db/src/index/vector/engine/ivf/pq/build.rs).
The database already samples stored vectors before calling training. Borrowing
that existing sample adds no preparation step. Benchmark the store-to-build
path as well, so its sampling and persistence costs remain visible.

## Interface and separate compilation

The first generated library needs only standard Rust slice/vector types and
its own result record. The following is a proposed Rust binding shape, not
new Surface syntax:

```rust
pub struct Training {
    pub values: Vec<f32>,
    pub k: usize,
    pub dimensions: usize,
    pub iterations: usize,
    pub inertia: f64,
}

#[inline(never)]
pub fn train(
    sample: &[f32],
    dimensions: usize,
    k: usize,
    max_iterations: usize,
    seed: u64,
) -> Training;
```

The database adapter constructs its existing `Centroids` and `Fit` by moving
the returned vector and scalar fields. It must not clone the vector or
allocate a second backing buffer. Keeping the result type in the generated
library avoids making that library depend on the database crate that calls
it. This is a typed Rust library interface built with the same toolchain;
it is not a promise of a stable C ABI or direct compatibility with private
Rust layouts.

The acceptance build uses a separate `rlib`, LTO disabled and a non-inlined
public entry for both the Vive and matched Rust libraries. Inspect the call
site to confirm the call remains. Measure the same complete function with
and without that boundary in each language; retain absolute elapsed time as
well as ratios. A nonzero fixed call cost is acceptable if complete-operation
measurements meet the performance target. Tiny and empty cases stay in the
report even when the call dominates them.

Keep seeding, assignment, centroid updates and scratch allocation inside
the library. No host callbacks for point access, mutation or iteration. The
shared numerical-library dependency described below must use the same
linkage on both sides. No cached/precomputed distances supplied by the
benchmark harness. The
initial interface owns its scratch and output allocations just as upstream
does. Reusing scratch across calls can be a later API and matched-control
experiment, not an unreported advantage.

## Language and compiler work

The current direct host backend supports scalar words/bools, read-only
records, and slices of declared records or strings. It cannot express this
port yet. Add reusable
language capabilities through the shared resolved procedure representation:

- `f32` and `f64` arithmetic, comparisons, conversions and finite checks with
  explicit rounding/evaluation behavior; wrapping integer operations for
  the RNG.
- Typed owned numeric vectors, borrowed slices and disjoint mutable slices;
  moving an owned vector through a result record without copying its data.
- Compositional procedure calls and local helpers, fixed-size accumulators,
  optional scratch state and the existing scoped traversal mechanism.

These are general operations, not a built-in `kmeans` opcode or handwritten
Rust implementation hidden behind a Vive declaration. Surface can continue
emitting low-level source while the parser team develops its syntax. Keep
the single shared procedure/operand representation and backend admission
clear; do not create another incompatible mini-language for numeric code.
The Rust backend must allocate these returned buffers as real Rust vectors.
The existing C value runtime does not acquire Rust `Vec` compatibility by a
cast; allocator ownership and destruction must agree at the boundary.
A monomorphic trainer does not require arbitrary source generics first.

Preserve upstream's 16-lane accumulation order, `f32` assignment scores,
`f64` centroid sums and final inertia, strict tie decisions, RNG stream,
clamping and early termination. Do not enable fast-math or remove bounds
safety to obtain a win. Exercise zero dimensions, empty samples, zero
iterations, repeated points, empty clusters and the supported non-finite
input behavior explicitly. The scoped traversal proof and Rust borrow checker
cover their stated boundaries; neither is a proof of this numerical
algorithm or of the complete compiler.

In particular, clamp `k` to the point count, not the distinct-point count;
ignore trailing floats outside a complete point; and preserve the empty
result for zero dimensions. The lazy own-distance array is computed at the
first empty cluster, after any earlier centroid updates, and reseeding does
not recompute sums/counts. Real builds call `Clusterer::fit` on `KMeans` with
its existing 25-iteration policy. The free `train` function's explicit cap
is useful for focused tests but must not shorten the production comparison.

The closure also includes the shared
[`squared_euclidean` kernel](https://github.com/sourcenetwork/defradb.rs/blob/76e33a06a85d4e5108a59f2aac92070df70e51de/crates/defra-core/src/vector/kernel/mod.rs)
used for final inertia and PQ distances. Unlike training's local `f32`
distance helper, it widens to `f64` and selects a CPU SIMD tier. A scalar
replacement is not automatically equivalent in either bits or speed. Keep
the same kernel dependency on both sides initially and label it as reused
Rust; moving it into generated code requires explicit SIMD/target support
and its own parity checks. Do not quietly substitute a cheaper arithmetic
path or call an unchanged numerical library a completed kernel port.

A pinned-source probe makes the arithmetic distinction concrete: for point
`4097` and centroids `[4096, 4097]`, training's norm/dot expression chooses
centroid 0, while `Centroids::nearest` chooses centroid 1. Preserve both
expressions. For PQ, carry the book-shape invariant from the built-in trainer or the
persisted decoder: `k * dimensions <= values.len()`. `from_books` alone does
not establish it, nor does an arbitrary implementation of `Clusterer`. A foreign
import needs a single shape check before a safe
bulk view is exposed; repeated checks in each distance are unnecessary.
The natural-number index lemma does not itself prove fixed-width arithmetic
cannot overflow.

## Acceptance workloads

1. **Complete training:** Run the unchanged Rust function and separately
   compiled Vive replacement from the same public input. Include seeding,
   every iteration, scratch/output allocation and a separately stated output
   destruction policy. Compare centroid bits, cluster count, iteration count
   and inertia, alongside independent small-case oracles. Use the pinned
   K-means tests and real-corpus fixture, plus tails around the worker cutoff
   and non-multiple-of-16 widths. Time first invocation and repeated fits.
    Retain upstream Rust, cutoff-first Rust and an equivalent separately
    compiled Rust control. The earlier assignment pilot's largest short-input
    gain came from the cutoff; do not attribute that existing algorithmic
    difference to new float lowering.
2. **Real IVF build:** Replace `KMeans::fit` in the actual database crate, then
   run `IvfFlat::build` and `IvfPq::build` over stored vectors. Time reservoir
   sampling, training, residual/PQ work, encoding and persistence together;
   report training as a component of that total. Check persisted centroids,
   codebooks, assignments, reopen behavior and search recall. Prepared sample
   timing alone is insufficient for this acceptance step.
3. **Boundary and resource accounting:** Use the same release options,
   affinity, worker budget, input corpus, seed and output checks. Rotate
   method order, retain all samples and state cache conditions. Record
   allocations, bytes copied and peak resident memory in separate untimed
   runs. Confirm zero sample-copy and zero per-element adapter allocations;
   the algorithm's own allocations are expected and counted.

Record the selected SIMD tier and floating-point contraction flags. Bitwise
comparison means the same target, tier and linkage; it does not assert an
unproved cross-architecture bit guarantee.

Both memory-backed and persistent-store builds matter. The locked registry
dependencies have now been recovered without changing versions or the lockfile.
On Linux x86_64 with Rust 1.99.1, the default-feature database vector-test target
compiled offline in the `super-dev` profile. The retained executable then ran
the full default vector-test target: 255 passed, zero failed, 16 upstream
measurements ignored, and zero filtered out. All 271 discovered identities
are accounted for in the [readiness result](results/defradb-vector-suite.md).
This build retains an earlier direct-host ordering overlay; it contains no
Vive numerical port. These Rust results do not establish the generated
training or store-to-build substitution acceptance above. The 16 ignored
workloads remain unrun. Training speed and full-build speed must be reported
separately.

The first deliverable is the generated complete `train`, its non-inlined
Rust binding and complete-training evidence. The next is the actual IVF
substitution with store-to-build evidence. Product quantization then widens
the same numerical component; asynchronous graph search remains a separate
project.
