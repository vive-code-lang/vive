# Indexed deque removal

`deque_swap_remove_front<T>` and `deque_swap_remove_back<T>` return the item at a logical index and fill its place with the chosen endpoint. Both take constant time. A missing index returns the deque unchanged. When the requested index is already the endpoint, the operation takes just that item. The other residents retain their original allocations. [Implementation](../../std/owned_deque.vive) · [Rust 1.88 method inventory](../deque-transfer/results/rust-vecdeque-1.88.tsv)

The implementation checks the endpoint, takes the indexed item straight into the output and moves the endpoint into the vacated cell. If the positions coincide, the endpoint is already vacant. For distinct occupied positions, the Reference operation moves the endpoint into the vacancy. The local Lean proofs follow the actual `slots.has`, `slots.take` and `slots.move` operations, including their effects on the allocation table. The native emitter and host C compiler remain trusted. [Reference proofs](Removal.lean)

The [removal](probe.vive) and [exchange](resident_swap.vive) probes share
[ring setup and disposal](../deque-filter/items.vive) with range drain and
retention. Each item has a distinct identity and a mandatory payload. The
exchange probe repeats the payload tags so equal values still have to keep
their original allocations. Both probes drain the live prefix on refusal.

The removal probe [records the original slot and allocation](audit.c) when each value leaves the ring. GCC 13 and Clang 18 each passed 384 Rust comparisons, 984 native histories and 13 Reference cases. Each native run matched 4,932 original payload and position observations and handled 520 allocation failures.

From `core/`, follow the [collection setup](../collections/README.md#check-the-operation)
and run both probes.

```sh
python3 bench/deque-swap/check.py --sanitize
python3 bench/deque-swap/check_resident_swap.py "$(mktemp -d)/swap" "$PWD"
```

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

The third arm used an experimental occupied-slot exchange in a different compiler build. Compared with ordinary Vive, it made 65,536-word back removal about 5.4% slower in both layouts. It made alternating owning removals about 8% faster. Generic front and back removals therefore use ordinary D42 operations. [All 192 ratios](results/strategies-ratios.tsv) · [Two-layout comparisons](results/selection.json)

The original run admitted 384 of 508 triples across 64 cells. Each admitted child used at least 98.3% of its elapsed time on CPU, with zero busy ticks on the sibling. The selection build reproduced all eight ordinary-Vive and stock-Rust executables used in that cohort, after remapping the source path embedded by Rust. The original experimental compiler and elapsed run retain their own source pins. [Source lineage](results/source-lineage.json) · [Protocol](results/strategies-protocol.json) · [Groups](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-swap/results/strategies-groups.jsonl.gz) · [Samples](https://github.com/vive-code-lang/vive/blob/024f6d58d2060cc162b623c38ca296cfc50fe370/core/bench/deque-swap/results/strategies-samples.jsonl.gz)

Run `python3 bench/deque-swap/measure.py --out /tmp/vive-deque-removal` for functional and allocation controls, or add `--cpu ID` on an available isolated core for a fresh ordinary-Vive/Rust comparison. The [driver](measure.py) adds the [historical full exchange](full-swap-control.vive.inc) to a temporary copy of the SDK. That provider instantiates the [batch](workload.vive) with the historical exchange and both current removals. The batch has no access to the private ring layout. The batch includes self-swaps, both removal directions, alternating removals, endpoints and misses.

## Swapping two residents

`deque_swap<T>` exchanges the elements at two logical indices in place. Both indices must be in range. A self-swap succeeds, an invalid index returns the original deque on the refusal exit, and a successful swap preserves the ring head, backing, occupancy bitmap and capacity. The operation takes constant time and allocates nothing. It can swap non-disposable resources because it refills the first vacancy even if the move from the second slot refuses. Rust 1.88 `VecDeque::swap` panics on an invalid index. [Library operation](../../std/owned_deque.vive) · [Rust declaration](https://doc.rust-lang.org/1.88.0/std/collections/struct.VecDeque.html#method.swap)

The original-address replay ran 2,677 Rust cases and 3,409 pristine and observed native histories. It covered 1,191 wrapped rings, 630 distinct exchanges, 205 self-swaps, 1,910 bounds refusals and 664 denied setup allocations. The host checked 30,477 original payload addresses as well as the exact head and occupancy bytes. All 54 sampled Reference outcomes agreed. A client with a live ring-element loan fails checking. The refill and cell-update equations complement the existing sparse take and move proofs. [Native and Rust replay](check_resident_swap.py) · [Sparse take, move and refill equations](Removal.lean)

The [single-exchange clients](resident_cost.vive) use the installed `deque_swap`.
Their inputs are length, number prepended, shape and spare capacity. Shapes
0 through 3 exchange endpoints, swap the midpoint with itself, exchange the
two items across the midpoint or request a missing index. This wrapped case
returns `15600976950247` for both layouts.

```sh
.lake/build/bin/nativeC reference bench/deque-swap/resident_cost.vive swap_cost_word 8 4 2 0
.lake/build/bin/nativeC reference bench/deque-swap/resident_cost.vive swap_cost_owner 8 4 2 0
```

Clang 18.1.3 compiled the ordinary Vive implementation and a C++20 bounds-checked wrapper around `std::swap(q[left], q[right])` on libstdc++ 14 `std::deque`. Both used 8-byte words or 16-byte owning descriptors. The 32 cells isolate the logical swap from setup and destruction. In that study, renaming the benchmark comparator left the C and Clang objects for both swap-removal workloads unchanged. At 65,536 elements with the logical midpoint at the physical wrap, exchanging adjacent words used 41 Vive instructions and 57 Clang++ instructions, while owning values used 47 and 80. Self-swaps used 11 and 25 for words, 11 and 36 for owners. [All matched instruction counts](results/resident-swap/clang-cost.tsv)
