# Indexed deque removal

`deque_swap_remove_front<T>` and `deque_swap_remove_back<T>` return the item at a logical index and fill its place with the chosen endpoint. Both take constant time. A missing index returns the deque unchanged. When the requested index is already the endpoint, the operation takes just that item. The other residents retain their original allocations. [Implementation](../../std/owned_deque.vive) · [Rust 1.88 method inventory](../deque-transfer/results/rust-vecdeque-1.88.tsv)

The implementation checks the endpoint, takes the indexed item straight into the output and moves the endpoint into the vacated cell. If the positions coincide, the endpoint is already vacant. For distinct occupied positions, the Reference operation moves the endpoint into the vacancy. The local Lean proofs follow the actual `slots.has`, `slots.take` and `slots.move` operations, including their effects on the allocation table. The native emitter and host C compiler remain trusted. [Reference proofs](Removal.lean)

The checked probe uses a resource with no implicit disposer. It observes the original slot and allocation when each value leaves the ring and explicitly releases every resource. GCC 13 and Clang 18 each passed 384 Rust comparisons, 984 native histories and 13 Reference cases. Each native run matched 4,932 original payload and position observations and handled 520 allocation failures. Run `python3 bench/deque-swap/check.py --sanitize` from `core/` with the prepared `vive` and `nativeC` tools on hand. [Probe](probe.vive) · [Physical observations](audit.c)

## Performance

The benchmark builds a wrapped deque with room for all its elements. Each of the removal modes repeats indexed removal and reinsertion on the opposite end, then consumes the final deque in order. Construction, destruction and payload allocation are included. The Rust control uses `VecDeque::swap_remove_front` and `VecDeque::swap_remove_back`. The table gives median Vive/Rust elapsed ratios for 65,536 items. Each cell contains six admitted groups in each of two link layouts.

| Payload | Operation | Clock linked first | Kernel linked first |
| --- | --- | ---: | ---: |
| Word | Front removal | 0.957 | 1.012 |
| Word | Back removal | 0.976 | 1.029 |
| Word | Alternating removal | 0.953 | 0.989 |
| Owning | Front removal | 0.985 | 0.854 |
| Owning | Back removal | 0.994 | 0.879 |
| Owning | Alternating removal | 0.970 | 0.930 |

The third arm used an experimental occupied-slot exchange in a different compiler build. Compared with ordinary Vive, it made 65,536-word back removal about 5.4% slower in both layouts. It made alternating owning removals about 8% faster. Generic front and back removals therefore use ordinary D42 operations. The public module has no full-swap method. [All 192 ratios](results/strategies-ratios.tsv) · [Two-layout comparisons](results/selection.json)

The original run admitted 384 of 508 triples across 64 cells. Each admitted child used at least 98.3% of its elapsed time on CPU, with zero busy ticks on the sibling. The selection build reproduced all eight ordinary-Vive and stock-Rust executables used in that cohort, after remapping the source path embedded by Rust. The original experimental compiler and elapsed run retain their own source pins. [Source lineage](results/source-lineage.json) · [Protocol](results/strategies-protocol.json) · [Groups](results/strategies-groups.jsonl.gz) · [Samples](results/strategies-samples.jsonl.gz)

Run `python3 bench/deque-swap/measure.py --out /tmp/vive-deque-removal` for functional and allocation controls, or add `--cpu ID` on an available isolated core for a fresh ordinary-Vive/Rust comparison. The harness copies the benchmark-only full-swap comparator into a temporary copy of the deque module so the shared study can exercise swap, self-swap, both removal directions, alternating removals, endpoints and misses. No comparator is installed in the library.
