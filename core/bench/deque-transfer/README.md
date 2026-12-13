# VecDeque append, split and reserve

Append and split normalize each starting index once. They move one
resident at a time, wrapping each cursor at its own capacity. Either
ring can have a non-power-of-two capacity after exact reservation.
See the [mixed-capacity transfer client](../deque-exact/mixed.vive).

For word deques the [checked append and split proof](../../../proofs/lean/ViveProofs/Libraries/Authored/DequeTransfer/Family.lean)
includes the actual allocation decision and the entire transfer loop.
Splitting and then appending the suffix restores the original ring
without growing it. The caller retains the empty suffix allocation.
These results apply to the selected Reference workers on valid word
rings. The separate owner histories below exercise explicit settlement.

`deque_append` moves the donor's elements to the receiver in logical order. The empty donor keeps its allocation. `deque_split_off` keeps the prefix in the original backing and creates a suffix before the first move. `deque_reserve` takes an additional count and checks the length sum before growing. A refused allocation leaves the input sequences available. The library moves the shorter wrapped segment when a larger allocation changes its physical position. The implementation uses checked slot operations and admits elements that require explicit settlement. [Deque source](../../std/owned_deque.vive) · [Rust 1.88 method census](results/rust-vecdeque-1.88.tsv)

The [transfer probe](transfer.vive) settles elements from both rings on refusal. The [timed workload](workload.vive) uses [shared fill and pop operations](data.vive) and records each ring’s final length.

The conformance program compares stock Rust with two independently wrapped rings, invalid cuts, refused allocations and reuse of the empty donor. On each sanitizer host, 1,742 stock histories, 29,878 native allocation and settlement histories, and 157 Reference executions passed. Both hosts observed 276 refills using the donor's original allocation and occupancy table. The checker rejected using the same deque as both append arguments and splitting while a resident was borrowed. [Conformance program](check.py) · [Allocation and address observer](audit.c)

The Lean results cover ring arithmetic, shorter-segment relocation and the sequence of checked Reference moves for a bounded run with distinct occupied sources and distinct vacant targets. The moved values retain their order, other cells keep their original contents and the allocator state is unchanged. These theorems assume valid ring geometry. Native compilation and the C allocator remain separate validation boundaries. [Lean proof](Ring.lean)

## Native timings

Each sample constructs, operates on and empties the deques. The Rust program uses `std::collections::VecDeque`; each heap element is a `Box<[u64; 2]>`. Vive owns a two-word allocation with pointer and length metadata. Both contestants execute the same public operation sequence and output digest. Separate allocator runs count payloads, backing allocations and resizes. [Vive workloads](workload.vive) · [Rust workloads](clock.rs) · [Allocation counts](results/allocations.tsv)

At 65,536 elements the values below are paired median Vive/Rust elapsed-time ratios. The two values use driver-first and kernel-first link order. The full experiment covered 4,096 and 65,536 elements, two element types, ten modes and both layouts. It admitted 640 of 1,003 four-arm groups. Every admitted child had zero busy ticks on its SMT sibling and at least 98.28% CPU time relative to wall time. [Times and inclusive quartiles](results/full-growth-transfer.tsv)

| Lifecycle | Words | Heap owners |
|---|---:|---:|
| One wrapped deque, build and pop | 1.125 / 1.000 | 0.786 / 0.817 |
| Append with spare capacity | 1.527 / 1.445 | 1.045 / 1.075 |
| Append with receiver growth | 1.234 / 1.214 | 1.073 / 1.092 |
| Append to a smaller receiver | 1.274 / 1.290 | 1.120 / 1.128 |
| Split at the middle | 1.478 / 1.335 | 0.846 / 0.876 |
| Split at zero | 1.312 / 1.272 | 1.087 / 1.123 |
| Split at the end | 1.120 / 1.001 | 0.786 / 0.820 |
| Reserve and refill a partially occupied ring | 1.877 / 1.802 | 1.057 / 1.108 |
| Grow from zero | 1.273 / 1.140 | 1.061 / 1.091 |

The selected implementation preserves the previous generated C, two workload objects and four Vive executables for the maintained wrapped-growth clients. An earlier implementation generalized the push growth path and slowed the existing 65,536-word workloads to 1.97–2.48 times their published time. Cutting transfers into contiguous runs missed the prespecified 5% improvement threshold in both link layouts. Across the new lifecycles, separating the full-growth helper sped up 65,536-word reserve-and-refill by 35–40%, but also slowed single-ring build/pop, spare append and middle split. The implementation with a separate spare-insertion helper also regressed. The independent existing-client comparison admitted 256 of 403 four-arm groups. [Existing public comparison](results/former-existing.tsv) · [Chunked transfer comparison](results/masked-chunks.tsv) · [Existing clients with the full-growth helper](results/full-growth-existing.tsv) · [Spare-insertion measurements](results/spare-growth-transfer.tsv)

From `core/`, build `lake build vive nativeC Vive.Core.Reference.Operations`, run `lake env lean bench/deque-transfer/Ring.lean` and `python3 bench/deque-transfer/check.py --sanitize`. With Clang 18 and Rust 1.88 selected through `CC` and `RUSTC`, `python3 bench/deque-transfer/measure.py --out /tmp/vive-ring --cpu <free-cpu>` runs the paired Rust comparison. Omit `--cpu` for correctness and allocation controls. [Four-arm runner](compare_growth.py) · [Source and timing pins](source-lineage.json)
