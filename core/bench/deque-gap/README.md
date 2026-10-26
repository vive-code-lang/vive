# Sparse growth and deque resource custody

`slots.reserve_gap cells capacity cut` inserts vacant slots at a cut in indexed storage when capacity grows. A cut may equal the current capacity. An out-of-bounds cut takes the failure exit. A valid request at or below the current capacity succeeds without allocation. Allocation refusal leaves the original slots and their owners intact. The Lean reference uses the same gap function whose size, resident order and wrapped sequence are proved in the storage model. [Storage model](../../Vive/OwnedSlots.lean)

The sparse client exercises every occupancy mask for zero through six cells. Cases include cuts at both ends and in the middle, invalid cuts, capacity overflow and refusal of each physical allocation. The ring client rotates a full deque before pushing at either end. Its elements require explicit settlement. A refused push can retry with the original item or settle it. The native allocator forces successful resizes to move, and records every original payload by address, size and contents when released. [Sparse client](sparse.vive) · [Deque client](pending.vive)

From `core/`, run the public checker, interpreter and generated C with the native address and undefined-behavior sanitizers.

```sh
CC=gcc python3 bench/deque-gap/check.py --sanitize
```

The suite checks 40,356 sparse histories, 4,080 wrapped-deque histories and 102 reference runs. Rejected clients attempt growth under a live loan and implicit disposal of a deque containing an unsettled resource.
