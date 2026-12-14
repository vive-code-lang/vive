# BinaryHeap storage and borrowed slices

Use [`heap-owner-build-pop`](workload.vive) to measure construction and extraction of owning elements in priority order. The other heap cases insert a scan, clear or reserve operation between construction and extraction. [Run a collection comparison](../collections/README.md#measure-a-change) · [Case definition](../../../benchmarks/cases/stdlib/queues/std_queue_heap_owner/case.toml)

The [shared heap slice](probe.vive) spans the initialized array in heap order. Its first element is the maximum. Each element borrows its original resident. Clearing drops the residents and retains the backing allocation. Both reserve operations interpret their argument relative to the current length. A failed reserve retains the original heap and capacity.

Run `python3 bench/heap-storage/check.py --sanitize` from `core/` after the [collection setup](../collections/README.md#check-the-operation). The rejection cases read the slice length after attempting to reserve or clear the heap, keeping the loan live across the call. The Rust 1.88 oracle exercises the corresponding stock operations.

To release spare capacity, call `heap_shrink_to(edit heap, minimum)?` or
`heap_shrink_to_fit(edit heap)?`. Shrinking keeps every item in its
original position. In draft clients that pass `edit minimum`, remove
`edit` from that argument. The floor is a read-only value.
[Shrink histories](../sequence-shrink/README.md)

The storage, drain and retain probes open a child of the slice returned by `heap_as_slice`. Their [shared observer](observer.h) checks its address and length. An empty slice has a null address, so the allocation log identifies any reserved backing.

At Core `6110b259`, the earlier probes left the slice unused. The checker accepted the mutation, so the refusal test stopped before the allocation histories ran.

In the recorded study, GCC 13 and Clang 18 each passed 224 stock histories, 3,376 native allocation histories, 93 Reference runs and four checker refusals. Each native run set observed 16,170 resident owner reads, 440 retained backings and 540 empty views. The checker rejects dropping a parent with an outstanding view, mutating a borrowed heap and clearing a resource with no disposer. [Storage.lean](Storage.lean) proves that the Reference interpreter’s full view and element borrow preserve the original resident, slots and memory under the stated bounds.

## Oversized reserve and later allocation failure

The trace reserves `u64::MAX` additional elements, then tries to insert another owner. Native checks whether the byte size fits before calling the allocator. Reference can count a nonempty request even when its abstract budget rejects it. Checked addition can also reject the request before either allocator sees it. See the growth and execution policies in the [language specification](../../spec/SPEC.md). Under these policies, the same injected ordinal can select different operations.

The [18 recorded histories](results/denial-sites.tsv) include all three traces at ordinals 0–4 and no denial (−1). Four equal-ordinal comparisons yield different success flags. Matching failures by allocation site instead gives the same ordinary failure and number of released payloads in each of the following cases.

| Allocation site | Host call | Reference request |
| --- | ---: | ---: |
| First refill payload in an empty heap | 0 | 1 |
| First refill backing in an empty heap | 1 | 2 |
| Refill payload after clearing a one-element heap | 2 | 3 |

Every Reference report settles every created owner and finishes with zero held units. The native audit identifies each original payload through the value stored in its allocation. Reference release columns are its own creation IDs. The probe at `2bee590e` extends the `34fad31b` library base. The native checks used the b69 compiler. The 18 full Reference reports and storage proof used the D38 Lean artifacts.

## Performance against Rust 1.88

The benchmark builds a heap with increasing keys. It applies the selected operation and then pops the remaining elements. Word payloads are unsigned 64-bit values. Owner payloads hold two words each, with a 16-byte resident descriptor in both languages. At sizes 0, 1, 4 and 17 the Reference interpreter checks the same independent digest model used by both native implementations. At 4,096 and 65,536 elements both native implementations check the digest and record allocations.

At 65,536 elements, the entries below are Vive time divided by Rust time. Each cell shows the clock-first and kernel-first link orders. These are whole-lifecycle measurements.

| Operation | Words | Owners |
| --- | ---: | ---: |
| Build and pop | 1.345 / 1.374 | 1.556 / 1.420 |
| Scan, then pop | 1.342 / 1.373 | 1.542 / 1.412 |
| Clear | 2.198 / 2.260 | 1.341 / 1.095 |
| Clear and refill | 1.548 / 1.554 | 1.517 / 1.360 |
| Reserve and refill | 1.343 / 1.364 | 1.552 / 1.401 |
| Reserve exact and refill | 1.347 / 1.360 | 1.549 / 1.410 |
| Reserve zero | 1.366 / 1.346 | 1.549 / 1.414 |
| Scan empty, then fill | 1.342 / 1.347 | 1.559 / 1.419 |

The timed source was `8bca0b2c`, using Clang 18.1.3 and Rust 1.88 with x86-64-v3. Each of the 64 cases has eight pairs balanced across both orders. Of 609 attempted pairs, 512 met the CPU-time and sibling-isolation thresholds. Rust was faster in both layouts for all 16 large payload/operation combinations. Run `python3 bench/heap-storage/measure.py --out /tmp/vive-heap-storage` for the functional controls. Add `--cpu <logical-cpu>` to run the paired measurement. [All paired results](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/heap-storage/results/paired-rust.tsv) · [Allocation and digest controls](results/allocations.tsv) · [Rust method mapping](results/rust-methods.tsv)

## C++20 and Rust on the same clock

The C++20 control uses `std::vector` with `std::push_heap` and `std::pop_heap`. A scan reads the underlying elements in heap order. The two C++ reserve cases both call `vector::reserve` with the required capacity. Its owning element contains a pointer and a length, matching the 16-byte Vive and Rust resident descriptors on x86-64. Each owns one separate 16-byte payload. [C++ workload](clock.cpp)

On Clang 18 and GCC 13, each toolchain passed 576 native executions, 64 Reference cases and 96 allocation histories. In the two growth cases C++ allocated a second backing and freed the first. Vive and Rust each used one backing and one realloc. All three released every payload.

The timing used source `261612e0`, Clang 18.1.3 with libstdc++ 14, and Rust 1.88 at `-O3 -march=x86-64-v3` or its Rust equivalent. The sizes were 4,096 and 65,536. All six arm orders passed in each of the 64 cells. Of 462 attempted triples, 384 were admitted. Each of the 1,152 admitted children reached at least 99.71% CPU time relative to wall time and recorded zero busy ticks on its SMT sibling.

| 65,536 elements | Vive / Rust, words | Vive / C++, words | Vive / Rust, owners | Vive / C++, owners |
|---|---:|---:|---:|---:|
| Build and pop | 1.360 / 1.355 | 0.936 / 0.973 | 1.552 / 1.416 | 1.218 / 1.197 |
| Scan, then pop | 1.370 / 1.356 | 0.934 / 0.968 | 1.536 / 1.408 | 1.218 / 1.193 |
| Build and clear | 2.200 / 2.260 | 2.179 / 2.215 | 1.346 / 1.093 | 0.902 / 0.879 |
| Clear, refill and pop | 1.538 / 1.562 | 1.145 / 1.182 | 1.517 / 1.349 | 1.118 / 1.093 |

Each pair gives driver-first and kernel-first link order. Keys increase during construction, so a new maximum rises to the root on every push. The other four modes, absolute times and interquartile bounds are in the complete tables. [Vive / Rust](results/261612e0-vive-rust.tsv) · [Vive / C++](results/261612e0-vive-cpp.tsv)

## Shared heap iterators

The [wrong-view client](iterator-owner.vive) opens a position over one
shared heap and tries to advance it with another. The checker, Reference
reader and native exporter all reject the substitution. From `core/`, check the
typed readers against Rust and inspect the diagnostics with

```sh
CC=gcc RUSTC="$(rustup which --toolchain 1.88.0 rustc)" \
  python3 bench/heap-storage/check_iterator.py "$PWD" NEW_PRODUCTS
```

`heap_iter` yields references in the backing vector’s current order. A clone shares the original heap and has an independent position. Each iterator reports its exact remaining length after moving from either end. A returned item stays usable after both positions close. [Retained heap resident](../../spec/examples/shared-heap-resident.vive)

On source `08bf8fe4` and compiler `50c0fc9e`, 2,100 ordinary Rust comparisons and 1,230 denied allocation histories ran with the same two-word owning payloads. Both native builds matched, including every selected value, remaining count and released payload. All 62 sampled Reference runs agreed. No allocation occurred during opening, iteration or cloning. Rust also checked each yielded pointer against its own heap slice. The checker, Reference and native export rejected using an iterator with another heap.

The eight marked lifecycles include heap construction, insertion, shared iteration, cloning, the selected result and destruction. The largest mixed case used 123,315 guest instructions in Vive and 121,360 in Rust for 255 owning payloads. With an empty heap the counts were 760 and 226. These costs include allocation and disposal. [Rust control](iterator.rs) · [Measurement](profile_iterator.py)
