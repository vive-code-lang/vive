# Sparse growth and deque resource custody

`slots.reserve_gap cells capacity cut` inserts vacant slots at a cut in indexed storage when capacity grows. A cut may equal the current capacity. An out-of-bounds cut takes the failure exit. A valid request at or below the current capacity succeeds without allocation. Allocation refusal leaves the original slots and their owners intact. The Lean reference uses the same gap function whose size, resident order and wrapped sequence are proved in the storage model. [Storage model](../../Vive/OwnedSlots.lean)

The sparse client exercises every occupancy mask for zero through six cells. Cases include cuts at both ends and in the middle, invalid cuts, capacity overflow and refusal of each physical allocation. The ring client rotates a full deque before pushing at either end. Its elements require explicit settlement. A refused push can retry with the original item or settle it. The native allocator forces successful resizes to move, and records every original payload by address, size and contents when released. [Sparse client](sparse.vive) · [Deque client](pending.vive)

From `core/`, run the public checker, interpreter and generated C with the native address and undefined-behavior sanitizers.

```sh
CC=gcc python3 bench/deque-gap/check.py --sanitize
```

The suite checks 40,356 sparse histories, 4,080 wrapped-deque histories and 102 reference runs. Rejected clients attempt growth under a live loan and implicit disposal of a deque containing an unsettled resource.

## Native workloads

[Release timings and allocation counts](RESULTS.md)

The wrapped clients reserve `n` entries, fill them, rotate by zero, one quarter, one half or three quarters of the length, then push one more element and drain from alternating ends. One client stores words directly. The other allocates a separate two-word owner per element. Rust uses `VecDeque` with the same initial capacity. C++ uses `std::deque`, which has no reserve operation. All three run the same element operations.

A second workload starts with four slots, repeatedly grows, wraps, and drains the original owned-record queue. The benchmark builds the previous implementation with its own compiler, runtime and stdlib, and uses the same wrapped clients for both Vive arms. The Python oracle checks order and contents. All four native arms check balanced frees, and the owning workloads require their exact two-word allocation counts. [Existing record workload](../owned-collections/deque.vive)

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/deque-gap/measure.py \
  --out /tmp/vive-deque-gap --cpu 30 --source-revision "$(git rev-parse HEAD)" \
  --previous-core /tmp/previous-vive/core --previous-revision "$previous_revision"
```
