# Consuming ordered iterators

The map transfers its original key/value record. The set transfers its original key. The consuming representation owns an arena of entries and an immutable tree topology. Each end walks a separate stack in the original free-slot buffer. The live slot count determines when they meet. This avoids a second tree, a traversal allocation, and deletion rebalancing. [Map](../../std/btree.vive) · [Set](../../std/btree_set.vive)

Both iterator types are opaque resources. The [map and set example](into.vive) selects the named disposer, `btree_into_drop` or `btree_set_into_drop`, for a partially consumed iterator. It releases remaining entries in ascending order. For maps, the key is released before its value. A plain `drop iter` is rejected.

If an element requires explicit settlement, the named disposer is also rejected. The [parcel example](pending.vive) tries `btree_into_release_empty` before each step. Refusal leaves the iterator available to yield another parcel. After the last transfer, `btree_into_reuse_empty` can return the empty collection while the caller still holds that parcel. The caller remains responsible for settling it.

The functional runner compares actual Rust `BTreeMap::into_iter` and `BTreeSet::into_iter` with a sorted deque and generated C. Cases vary insertion order, holes, tree height, forward/backward patterns, abandonment, and refused close followed by a complete drain. The allocator moves every successful resize and can deny each individual allocation. The tests compare the original allocation identity, size, first payload word and release chronology, and verify that the iterator makes no allocation beyond construction. The resource client explicitly settles each transferred value and a separate program is rejected for abandoning a resource iterator. [Vive clients](into.vive) · [Rust control](oracle.rs) · [Mandatory resources](pending.vive) · [Runner](check.py)

A separate Rust client records each actual `Drop` on an owned key and an owned map value. The native allocator sees the same owner identities and order when a client stops at any tested prefix. Capacities include odd reserves up to 265, underreservation with growth and alternating ends. The checker also rejects opening the private representation or faulting while an iterator is still live. [Tagged Vive client](tagged.vive) · [Rust Drop client](drop_order.rs)

The Lean model proves both traversal stacks fit under the degree-five minimum occupancy and arena-capacity assumptions. With unique resident slots, an endpoint transfer removes precisely its original logical rank. The tree's balancing implementation and native renderer are tested separately. [Model](Shape.lean)

```sh
CC=gcc-13 RUSTC=rustc python3 bench/btree-into/check.py --sanitize
lake env lean bench/btree-into/Shape.lean
```

## Complete-lifecycle benchmark

The six modes build the same tree in alternating low/high insertion order, then either drop the tree directly, consume forward, consume backward, alternate ends, consume one quarter and dispose of the rest in order, or alternate ends after erasing and reinserting keys. The map payload is a separately allocated two-word owner in all three languages. Each taken entry contributes its original key and payload to the result. Each step observes the exact remaining length. The set uses the same keys.

Rust uses the standard owning, double-ended iterator for each collection. C++ uses `std::map::extract` or `std::set::extract` with the first or last iterator and extracts the remaining nodes in ascending order on partial disposal. Allocation accounting runs separately from the uninstrumented clock. [Vive map](map_into.vive) · [Vive set](set_into.vive) · [Rust](controls.rs) · [C++](controls.cpp) · [Independent digest](measure.py)

```sh
CC=gcc-13 CXX=g++-13 RUSTC=rustc python3 bench/btree-into/measure.py \
  --out /tmp/vive-btree-into --source-revision "$(git rev-parse HEAD)" \
  --cpu "$BENCH_CPU" --target-ms 360
```

## Native results

At 65,536 original keys, these median milliseconds include construction, any edits, traversal and disposal. The ratios are medians of within-block Vive/Rust times. Mode 0 includes just construction and disposal. Subtracting independent medians would not isolate traversal.

| Lifecycle | Map Vive | Map Rust | Map C++ | Map V/R | Set Vive | Set Rust | Set C++ | Set V/R |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Build and drop | 10.097 | 7.953 | 11.785 | 1.265 | 9.494 | 4.804 | 7.036 | 1.978 |
| Forward | 11.178 | 8.056 | 11.306 | 1.394 | 9.929 | 4.814 | 7.390 | 2.066 |
| Backward | 11.352 | 8.015 | 11.464 | 1.417 | 9.973 | 4.784 | 7.337 | 2.080 |
| Alternating | 11.252 | 6.528 | 9.582 | 1.722 | 9.928 | 4.847 | 6.123 | 2.051 |
| Quarter then dispose | 10.570 | 7.953 | 11.245 | 1.322 | 10.029 | 4.798 | 7.235 | 2.097 |
| Erase/reinsert, alternate | 13.178 | 11.291 | 16.090 | 1.167 | 14.029 | 7.514 | 10.863 | 1.861 |

These runs used GCC 13.3, Rust 1.88 and x86-64-v3 on one F89 CPU. The primary comparison ran 12 blocks for each of 24 size/family/mode combinations, with every arm order twice. Another job used that CPU during startup and some early trials. We kept the original records, replaced all 59 early three-arm blocks with the same counts and order, and computed the 864-sample comparison from the corrected groups. The separate confirmation at 65,536 required all six orders for each of the 12 family/mode combinations. All three processes in an accepted block had to record zero busy ticks on the sibling and at least 98% CPU time relative to wall. Of 120 attempted blocks, 72 qualified. [Corrected comparisons](results/selected.tsv) · [Confirmation and quartiles](results/quiet.tsv)

At 65,536, the unpruned map created 65,536 two-word payloads in each language. Vive made three additional backing allocations and 42 resizes. The set used those same three allocations and 42 resizes. The matching build-only and full alternating rows have the same allocation counts. [Separate allocation audit](results/allocations.tsv)

## Insertion after a child split

A split promotes the child's median into the parent. The incoming key has already been compared with the parent's other keys, so the new median alone determines whether to descend left, descend right, or refuse a duplicate. The prior implementation restarted its parent scan. These comparisons time only the effect of changing that step, with otherwise identical builds.

At 65,536 interleaved inserts, the selected code used 0.881 and 0.892 times the prior set build/drop time in two independent link layouts. The same setup followed by alternating traversal took 0.885 and 0.902 times as long. With erasure and reinsertion, the ratios were 0.920 and 0.909. For map build/drop the two layouts gave 1.021 and 0.988. On the separate mixed ordered-map workload the ratios were 0.998 and 0.996.

Both source versions ran at 4,096 and 65,536 keys. Each pair used the same compiler, link order, CPU and repeat count. For each layout and workload, three accepted pairs ran with each source first. Acceptance required zero recorded sibling busy ticks and at least 98% process CPU time relative to wall for both processes. Of 470 attempts across 40 workload/layout combinations, 240 qualified. The 480 accepted processes ran for 290–422 ms each. [All paired ratios](results/split-routing.tsv) · [Owning workloads](measure.py) · [Ordered insert, lookup and erase workloads](../ordered/measure.py)

## Clearing and refilling

`btree_clear` and `btree_set_clear` release the tree's backing storage. The first insert materializes a new root. `*_clear_reuse` keeps the three backing allocations for a refill. Both dispose of entries in ascending key order, including the key before its value in a map.

The [clear and refill example](clear.vive) also tries `*_into_reuse_empty` before each consuming step. Refusal leaves the iterator ready to yield from either end. Compare the [Rust control](clear.rs) and the [timed workload](clear_clock.vive), which includes disposal followed by fresh allocation. The [first insertion example](unreserved.vive) recovers a refused vacant entry's original key, reopens empty bounds and cursors, then retries.

On GCC 13 and Clang 18, the sanitizer suite checks 1,280 Rust-matched clear/refill histories per compiler, 340 observed release traces and 239 allocator-denial histories. First insertion and vacant entry insertion after `clear` cover 128 additional histories and 16 Reference runs. They include refusal after zero, one or two successful backing resizes, followed by another empty lookup, range, iterator recovery and retry. Six programs are rejected for disposing an unsettled resource or mutating a borrowed owner. The Lean file proves facts about the actual reference operations for count, take, release, header reset and zero-capacity allocation. The complete collection and compiler are exercised separately. [First insertion](unreserved.vive) · [Runner](check_clear.py) · [Lean proofs](Shape.lean)

At 65,536 keys, both stock Rust `clear` and Vive `clear` returned to zero heap blocks before final disposal. Vive `clear_reuse` retained three blocks, totaling 4,796,368 bytes for the map with two-word heap values or 4,272,080 for the set of words. The independent Linux/glibc probe measured allocator-usable bytes of live workload allocations at the tree-length boundary. All policies ended with zero blocks and zero bytes after disposal. [Live blocks and usable bytes](results/clear-memory.tsv) · [Allocation counts by lifecycle](results/clear-allocations.tsv)

```sh
CC=clang-18 RUSTC=rustc python3 bench/btree-into/check_clear.py --sanitize
CC=clang-18 RUSTC=rustc python3 bench/btree-into/measure_clear.py --out /tmp/btree-clear
# Add --cpu "$BENCH_CPU" to run the paired timing protocol on a reserved SMT pair.
lake env lean bench/btree-into/Shape.lean
```

### Complete lifecycle timings

The clock includes construction, optional erasure and reinsertion, every clear and refill, and final disposal. The same Vive executable selects each policy by argument. We used Clang 18.1.3, Rust 1.88.0 and x86-64-v3, 4,096 and 65,536 original keys, and both driver/kernel link orders. Each of 48 cells has eight accepted, order-balanced blocks with one child per arm. We accepted 384 of 511 blocks. All 1,536 accepted children used at least 98.29% CPU time relative to wall time with zero sampled busy ticks on the sibling. Values below are paired median time ratios. Each pair lists driver-first then kernel-first. [All ratios, quartiles and absolute times](results/clear-ratios.tsv)

| Lifecycle at 65,536 | Map clear / Rust | Map clear / reuse | Set clear / Rust | Set clear / reuse |
|---|---:|---:|---:|---:|
| Clear once, no refill | 1.468 / 1.441 | 1.005 / 1.011 | 1.933 / 1.945 | 0.997 / 1.000 |
| One full refill | 1.320 / 1.323 | 1.105 / 1.117 | 2.141 / 2.179 | 1.169 / 1.178 |
| Four full refills | 1.289 / 1.296 | 1.243 / 1.288 | 2.346 / 2.389 | 1.389 / 1.414 |
| Fragmented tree, two full refills | 1.309 / 1.278 | 1.165 / 1.137 | 2.076 / 2.049 | 1.235 / 1.230 |

With four full refills, `clear_reuse` took 1.031 / 1.015 times Rust's map time and 1.674 / 1.693 times Rust's set time. Mode 0 constructs and disposes without clearing. Mode 5 refills only one sixteenth of the original size. The clock table includes both controls. The Rust comparisons cover full collection lifecycles. They do not isolate the cost of clearing alone.
