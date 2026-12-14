# Bounded vector drain

`drain := vector_drain(move vec, first, end)?` transfers the vector into an opaque `VectorDrain<T>` when `first ≤ end ≤ len`. It returns the original vector on invalid bounds. For example, opening `[1, 4)` on `[a, b, c, d, e]` allows a front step yielding `b`, a back step yielding `d`, and a front step yielding `c`. Both endpoints then report exhaustion, and finishing returns `[a, e]` in the original allocation. Empty ranges succeed and full ranges recover an empty vector with its original capacity. [Public operations](../../std/vector_into_iter.vive) · [Runnable owners and mixed endpoints](range.vive)

| Operation | What the caller owns |
|---|---|
| `vector_drain_len<T>` | Reads the exact remaining count through a temporary shared reference. |
| `vector_drain_next<T>`, `vector_drain_next_back<T>` | Transfer the original item. Exhaustion returns the drain with no item. |
| `vector_drain_finish_empty<T>` | Recovers the vector when empty. A premature call returns the drain intact so the caller can continue. |
| `vector_drain_close<T>` | Drops unread items from the front and recovers the vector. The checker admits this operation only when `T` has an implicit disposer. |
| `vector_drain_discard<T>` | Closes the drain, then drops the surviving vector. Requires an implicit disposer for `T`. [Held owner](../../std/tests/collections/drains.vive) |

`VectorDrain<T>` itself has a mandatory settlement obligation. A yielded resource may stay live while the caller recovers the vector, mutates it independently, and then settles or moves the yielded resource. The bounded API takes two word indices. A subsequent release added `vector_drain_slice<T>` for Rust’s live `Drain::as_slice` view. Other `RangeBounds` forms remain outside the bounded API. [Borrowed unread slices](../vector-cursor-slice/README.md) [Stable Rust 1.88 drain API](https://doc.rust-lang.org/1.88.0/std/vec/struct.Drain.html) · [Held resource client](range.vive)

In [the typed owner probe](range.vive), `visit` tests a premature
finish before choosing an endpoint. Its refusal handler explicitly discards
the drain. `held_trace` instead takes a mandatory `Duty` out of the drain
and keeps it live across recovery and a second push and pop. The
[timed client](workload.vive) fills the initial capacity with public
pushes and uses the same range and consumption modes for words and owners.

The library rotates the untouched tail ahead of the selection, reuses the double-ended consuming cursor, and retains the backing allocation. Opening takes O(range length + tail length) moves in the interior. A front or back yield takes O(1). Finishing an exhausted drain transfers the backing without copying the survivors. The Lean lemmas cover checked index arithmetic, stable rotation, both cursor endpoints and the recovered prefix and tail. Separate lemmas cover an unvisited range for the implementation comparisons. These results apply to the list and cursor model. [Range proofs](Range.lean) · [Endpoint proofs](../vector-iteration/Endpoints.lean)

## Ownership checks

GCC 13 and Clang 18 builds each passed 1,182 histories against Rust 1.88, 14,238 allocator and destruction histories, and 231 Reference executions. A separate mandatory-resource client passed 18 Rust histories, 90 allocation histories and 36 Reference executions per compiler. The checker rejected implicitly dropping a word drain, forging it outside the module, opening it with a live vector loan and closing it with an unsettled element type. Invalid Rust bounds used `catch_unwind` so the original vector could also be inspected. [Checked clients](check.py) · [Stock Rust oracle](stock.rs)

A separate instrumented export recorded the original backing and all payload addresses. Per compiler it checked 990 successful opens, 2,556 invalid-bound returns, 2,424 premature finish refusals and 174 early closes. Endpoint transfers returned the original payload pointers, survivors stayed in their original allocation and early closes released precisely the remaining selection in forward order.

## Native performance

Both languages reserve the same capacity, use public vector pushes, observe and restore the last element, perform the range operation, then pop and dispose the survivors. Words and two-word heap payloads share a driver and digest. Release builds use Clang 18.1.3 and Rust 1.88 targeting x86-64-v3. At 4,096 and 65,536 elements we accepted 512 of 617 order-balanced pairs across 64 workload and link-layout combinations. All admitted runs had zero sampled busy ticks on the SMT sibling and at least 98.10% CPU time relative to wall time. All 64 allocator cases had one backing allocation, no resize and the expected payload allocations. [Rust lifecycle](clock.rs) · [Vive lifecycle](workload.vive) · [Times and quartiles](results/eager-ratios.tsv) · [Allocator counts](results/allocations.tsv)

| Lifecycle at 65,536 elements | Word Vive / Rust | Heap-owning Vive / Rust |
|---|---:|---:|
| Build and empty the vector | 0.801 / 0.811 | 0.978 / 0.951 |
| Full range, front only | 1.222 / 1.235 | 1.037 / 1.018 |
| Suffix half, alternating | 1.052 / 1.060 | 1.039 / 1.003 |
| Interior half, alternating | 1.283 / 1.282 | 1.050 / 1.016 |
| Single middle element | 0.967 / 0.968 | 1.050 / 1.002 |
| Prefix quarter, close without yielding | 1.127 / 1.145 | 1.064 / 1.042 |
| Interior half, one back yield, then close | 1.088 / 1.101 | 1.034 / 1.008 |
| Empty middle range | 0.807 / 0.813 | 0.977 / 0.946 |

Each pair gives median elapsed time relative to Rust for driver-first and kernel-first link order. The alternating interior word case is the largest gap in these eight workloads. These ratios include input construction and final disposal.

Two candidates tried to avoid rotating an untouched tail. Deferring until the first back step improved a single middle word and an abandoned prefix, but cost 5.1% / 5.4% for alternating interior words. Deferring until the first public yield removed that loss and improved those word cases by 13–14% and 27–29%. It cost 5.4% for a full forward drain of owning items in both link orders. We kept the simpler eager implementation. Both studies ran all six permutations of eager, candidate and stock Rust. The selection rule required a gain of at least 5% in both link orders with both interquartile ranges on the same side of equality, and no material regression at 65,536 elements. [Deferred-tail comparison](results/deferred-comparison.tsv) · [First-yield comparison](results/first-yield-comparison.tsv)

The additional corpus used separately rebuilt eager `c4d4c8d3` and first-yield `c7a74152` executables with a shared Rust executable per case and layout. It admitted 192 of 220 triples across 32 cells. The minimum CPU/wall ratio was 99.15%, with zero sibling ticks. At 65,536 words, first-yield/eager measured 1.187 / 1.131 on the alternating prefix and 0.673 / 0.715 on untouched interior close. [All four additional geometries and both element types](results/additional-geometries.tsv)

| Additional lifecycle at 65,536 elements | Word eager / Rust | Heap-owning eager / Rust |
|---|---:|---:|
| Prefix half, alternating | 1.315 / 1.321 | 0.946 / 0.936 |
| Interior half, front only | 1.263 / 1.267 | 0.864 / 0.859 |
| Interior half, one front yield, then close | 1.081 / 1.083 | 0.840 / 0.835 |
| Interior half, close without yielding | 1.093 / 1.090 | 0.848 / 0.833 |

The original eight workloads were timed at eager `5d0edce3`, deferred `e5a1f323` and first-yield `5cc7537f`. The expanded workloads have their own sources and binaries. Run `python3 bench/vector-drain/check.py --sanitize` and `lake env lean bench/vector-drain/Range.lean` from `core/` after `lake build vive nativeC Vive.Core.Compaction`. For release controls, run `CC=clang-18 python3 bench/vector-drain/measure.py --out /tmp/vive-drain`. Add `--cpu <free-cpu>` for timings.

The [source lineage](source-lineage.json) maps the original experiment revisions to source-identical published commits after message cleanup. Each mapping preserves the full Git tree; recorded timings retain their original revision labels.
