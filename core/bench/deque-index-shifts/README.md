# Order-preserving deque insertion and removal

`deque_remove<T>` returns the element at a logical index. If the index is outside the deque, the operation refuses and the deque stays unchanged. For a valid index it takes that element and shifts the shorter of the prefix and suffix into the hole. It allocates no storage and requires no disposer for the element type. [Vive implementation](../../std/deque_storage.vive) · [Rust 1.88 inventory](../deque-transfer/results/rust-vecdeque-1.88.tsv)

Both indexed edits move the vacancy one slot at a time for fewer than
24 residents. Longer shifts use [`slots.move_within`](../sparse-run/README.md)
on each straight run and one adjacent move if the path crosses the end of
the backing. Either run can be empty. The long worker is cold, so it
doesn't force interval metadata on each ordinary slot put or take.

For a valid ring with space for the vacancy, the
[installed reader](../../Vive/Core/Reference/Library/WordDeque/Hole/Reader.lean)
checks the cutoff and both selected workers. The
[interval proof](../../Vive/Core/Reference/Library/WordDeque/Hole/Span.lean)
identifies every resident in an overlapping move and proves that all other
positions retain their contents. The
[path proof](../../Vive/Core/Reference/Library/WordDeque/Hole/Path.lean)
places the final vacancy at the requested endpoint. The short loop
runs at most 23 times and the long path has no loop. The reader
therefore bounds the number of Reference instructions independently of
the total distance. The number of residents moved still grows with the
distance. The [native observer](../deque-swap/audit.c)
records the original addresses and positions before each transfer and
checks them at the destination afterward. It includes both directions at
23, 24 and 25 residents with and without a crossing.

The [insertion and removal histories](trace.vive) use the same mandatory
`ShiftItem` with only two possible tags. A refused insertion returns its
offer to the caller, who settles it before draining the original ring.
The [timed clients](workload.vive) share the [fill and drain](../deque-swap/workload.vive)
with indexed swaps. They import `std.deque_storage` directly.

In the original removal study, GCC 13 and Clang 18 each ran 1,404 Rust comparisons, 1,734 sanitized native histories and 18 Reference histories. The observer checked 12,324 physical positions and allocation identities, including equal-valued owners. It also exercised 284 allocation failures during construction. The checked interface rejects removal while a shared loan of the deque is live. [Trace](trace.vive) · [Functional and ownership checks](check.py)

## Original scalar performance

Each timed call creates a wrapped queue, removes and reinserts an item up to 64 times, then drains the queue in order. Word elements occupy eight bytes. Each owning element points to a separate two-word allocation. The control creates and drains the same queue without any indexed operations. The table gives both clock-first and kernel-first link layouts for 65,536 elements. A ratio above one means Vive took longer than Rust. [Vive workload](workload.vive) · [Rust workload](clock.rs) · [All 48 rows](results/shift-ratios.tsv)

| Removal index | Word Vive/Rust | Owning Vive/Rust |
| --- | ---: | ---: |
| No removals | 0.837 / 0.949 | 1.030 / 1.047 |
| Alternating endpoints | 0.826 / 0.942 | 1.024 / 1.063 |
| Within seven of front | 0.816 / 0.930 | 1.029 / 1.036 |
| Within seven of back | 0.805 / 0.974 | 1.042 / 1.039 |
| Middle | 4.667 / 4.666 | 1.850 / 1.841 |
| Scattered | 3.703 / 3.682 | 1.481 / 1.481 |

For middle word removal, Vive took 2.517 and 2.542 ms, compared with Rust's 0.539 and 0.547 ms. At 4,096 elements the corresponding ratios were 8.066 and 8.107. This scalar implementation checked source occupancy and destination vacancy on each individual move. Rust 1.88 moves the shorter run with its wrapped-copy routine. The study admitted 384 of 500 elapsed pairs. Every accepted sample had at least 99.01% CPU/wall and zero busy ticks on its sibling. A separate grader reproduced the reported ratios from the saved rows. [Protocol](results/shift-protocol.json) · [Groups](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-index-shifts/results/shift-groups.jsonl.gz) · [Samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-index-shifts/results/shift-samples.jsonl.gz) · [Source lineage](results/source-lineage.json)

From `core/`, run `python3 bench/deque-index-shifts/check.py --sanitize` for the ownership probes. Both removal and insertion checks now replay every native input in Reference, including allocation refusals. Reference checks the status and digest. The native observer also checks which slots moved and which allocations were released. Run `python3 bench/deque-index-shifts/measure.py --out OUT` for native, Rust, Reference and allocation controls. Adding `--cpu ID` starts a fresh elapsed comparison.


## Indexed insertion

`deque_insert<T>` accepts any boundary from zero through the current length. It checks that boundary before growing. If growth refuses or the index is outside the deque, the caller retains the original item and deque. Otherwise it shifts the shorter prefix or suffix and fills the resulting vacancy. It uses the same shared shift as ordered removal. Rust 1.88 panics for an index beyond the length. [Source](../../std/deque_storage.vive) · [Rust method inventory](../deque-transfer/results/rust-vecdeque-1.88.tsv)

The Lean checks cover the actual final slot placement, refusal at an occupied target, and the new logical positions across wrap. In the original insertion study, GCC 13 and Clang 18 each checked 2,352 stock Rust comparisons, 3,347 sanitized native histories and 39 Reference runs. The native observer followed 26,158 original position/payload events. It saw 35 refused growth attempts and 1,281 out-of-bounds insertions that returned the supplied owner. A further 856 allocation failures occurred before insertion. The earlier removal corpus also passed against the shared scalar walk. [Proofs](Shift.lean) · [Insertion checks](insert_check.py)

The insertion benchmark removes an endpoint and reinserts that same element at the selected logical index. Each 65,536-element call performs 64 such operations before draining the table. The table gives both link layouts, clock-first and kernel-first, for the ordinary scalar implementation.

| Insertion position | Word Vive/Rust | Owning Vive/Rust |
| --- | ---: | ---: |
| Alternating endpoints | 0.976 / 1.029 | 0.964 / 0.969 |
| Within seven of front | 0.993 / 1.025 | 0.959 / 0.975 |
| Within seven of back | 0.995 / 0.979 | 0.964 / 0.967 |
| Middle | 4.363 / 4.504 | 1.743 / 1.765 |
| Scattered | 3.528 / 3.469 | 1.404 / 1.416 |

These numbers come from a separate three-arm run that included Rust, the shared scalar loop, and a private compiler with a checked bulk move. The eight original scalar/Rust executables matched the selection builds, including the path remap for Rust. The third arm retains its own source and language-review status. The earlier 57dc2738 removal-only study above remains a separate comparison. [96 scalar/Rust ratios](results/indexed-insert/scalar-rust.tsv) · [Sample records](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-index-shifts/results/indexed-insert/strategies-samples.jsonl.gz) · [Group records](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-index-shifts/results/indexed-insert/strategies-groups.jsonl.gz) · [Source lineage](results/indexed-insert/source-lineage.json)

Run `python3 bench/deque-index-shifts/insert_check.py --sanitize` and `python3 bench/deque-index-shifts/measure_insert.py --out OUT` from `core/` to rerun the insertion controls.
