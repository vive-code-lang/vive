# BinaryHeap storage and borrowed slices

The shared heap slice spans the initialized array in heap order. Its first element is the maximum. Each element borrows its original resident. Clearing drops the residents and retains the backing allocation. Both reserve operations interpret their argument relative to the current length. A failed reserve retains the original heap and capacity.

Run `python check.py --sanitize` with the Vive executables in `core/.lake/build/bin`. The Rust 1.88 oracle exercises the corresponding stock operations. On the checked Vive source, GCC 13 and Clang 18 each passed 224 stock histories, 3,376 native allocation histories, 93 Reference runs and four checker refusals. Each native run set observed 16,170 resident owner reads, 440 retained backings and 540 empty views. The checker rejects dropping a parent with an outstanding view, mutating a borrowed heap and clearing a resource with no disposer. [Storage.lean](Storage.lean) proves that the Reference interpreter’s full view and element borrow preserve the original resident, slots and memory under the stated bounds.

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

The timed source was `8bca0b2c`, using Clang 18.1.3 and Rust 1.88 with x86-64-v3. Each of the 64 cases has eight pairs balanced across both orders. Of 609 attempted pairs, 512 met the CPU-time and sibling-isolation thresholds. Rust was faster in both layouts for all 16 large payload/operation combinations. Run `python measure.py --out /tmp/vive-heap-storage` for the functional controls. Add `--cpu <logical-cpu>` to run the paired measurement. [All paired results](results/paired-rust.tsv) · [Allocation and digest controls](results/allocations.tsv) · [Rust method mapping](results/rust-methods.tsv)
