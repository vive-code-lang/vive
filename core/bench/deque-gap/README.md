# Sparse growth and deque resource custody

Use `wrap-words-head-quarter` to measure a deque that grows after its head has moved a quarter of the way around the ring. Other shapes in the case definition vary the head position. [Run a collection comparison](../collections/README.md#measure-a-change) · [Case definition](../../../benchmarks/cases/stdlib/queues/std_queue_wrap_words/case.toml)

The checked `reserve_gap<T>` procedure inserts vacancies at a cut when sparse storage grows. A cut past capacity or an allocation refusal leaves the original slots and their owners intact. A valid request within capacity succeeds without allocation. The source reserves storage and moves the suffix backward. The Lean model proves that these individual moves insert a gap without changing resident order. The native compiler lowers its checked instructions normally. The earlier whole-procedure C bulk-shift replacement has been removed; its historical timings do not describe this implementation. [Library source](../../std/sparse_gap.vive) · [Storage model](../../Vive/OwnedSlots.lean)

A full deque doubles its storage before moving any resident. If the prefix is shorter, it moves the prefix to the start of the new half and keeps the old head. Otherwise it moves the suffix to the end of the new half and advances the head. Ties move the prefix. An unwrapped ring moves no cells. The two ring theorems establish logical order for the individual `slots.move` operations on disjoint segments. [Deque growth](../../std/owned_deque.vive) · [`growRingPrefix` and `growRingSuffix`](../../Vive/OwnedSlots.lean)

The [sparse client](sparse.vive) runs the same slot operations through `gap_trace` with the library and `partial_trace` with the early-stop control. The library arm exercises every occupancy mask for zero through six cells. Cases include cuts at both ends and in the middle, invalid cuts, capacity overflow and refusal of each physical allocation. The ring client rotates a full deque before pushing at either end. Its elements require explicit settlement. A refused push can retry with the original item or settle it. The native allocator forces successful resizes to move, and records every original payload by address, size and contents when released. [Sparse client](sparse.vive) · [Deque client](pending.vive)

The following historical probe tests a specific admission rule. At Core `6110b259`, its `held` client passes checking and the probe stops at its expected rejection before it can report the history counts. To investigate that difference, run from `core/` with the [collection toolchain](../collections/README.md#check-the-operation).

```sh
CC=gcc python3 bench/deque-gap/check.py --sanitize
```

The suite checks 40,356 sparse histories, 7,072 [wrapped-deque histories](pending.vive) and 48 [lookalike histories](stop_at_hole.vive) that stop on an empty source after moving part of the suffix. Reference replays all three groups with the same allocation refusals. Rejected clients attempt growth under a live loan and implicit disposal of a deque containing an unsettled resource.

## Native workloads

[Ordinary source-loop baseline](source-loops/README.md) · [Shorter-segment release](shorter-ring/README.md)

[Original growth timings and allocation counts](RESULTS.md) · [Checked library and previous opcode](CHECKED-GROWTH.md)

The wrapped clients reserve `n` entries, fill them, rotate by zero, one quarter, one half or three quarters of the length, then push one more element and drain from alternating ends. The [word client](wrap_words.vive) runs the [shared lifecycle](wrap.vive) with an empty marker. The [phase benchmark](../../../benchmarks/cases/stdlib/queues/std_queue_wrap_phases/README.md) passes its clock to the same family. The [owning client](wrap_owners.vive) allocates two words per element. Rust uses `VecDeque` with the same initial capacity. C++ uses `std::deque`, which has no reserve operation. All three run the same element operations.

A second workload starts with four slots, repeatedly grows, wraps, and drains the original owned-record queue. The benchmark builds the previous implementation with its own compiler, runtime and stdlib, and uses the same wrapped clients for both Vive arms. The previous compiler must accept the wrapped clients. Its SDK comes from the previous checkout even when `VIVE_LIBRARY_ROOT` selects another library for the current arm. The Python oracle checks order and contents. All four native arms check balanced frees, and the owning workloads require their exact two-word allocation counts. [Existing record workload](../owned-collections/deque.vive)

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/deque-gap/measure.py \
  --out /tmp/vive-deque-gap --cpu 30 --source-revision "$(git rev-parse HEAD)" \
  --previous-core /tmp/previous-vive/core --previous-revision "$previous_revision"
```

The public left and right rotations also admit elements that require explicit settlement. Native and reference checks cover full and partially occupied rings, every start position at small capacities, both directions, zero or full-length rotations, excessive counts, and refused construction. The allocator observes each original payload at settlement. A negative source holds a resident reference across a rotation and is rejected. The Lean model checks that each spare-ring step succeeds and preserves the exact owner order, while a full ring needs only a new origin. [Rotation histories](check_rotate.py) · [Ring model](../../Vive/OwnedSlots.lean)

```sh
CC=clang python3 bench/deque-gap/check_rotate.py
CC=gcc python3 bench/deque-gap/check_rotate.py --sanitize
```
