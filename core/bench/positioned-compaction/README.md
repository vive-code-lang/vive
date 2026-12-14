# Positioned compaction custody

`if try compact.open(cur, vec, start)` starts a cursor at any position from zero through `vec.len`. The cursor keeps the prefix, allocation and capacity. `compact.next(cur)?` removes the next unread resident and opens a vacancy. `compact.next_back(cur)?` removes the last unread resident. An invalid start leaves the complete vector live and the cursor vacant. Omit `start` to open at zero.

The two [probes](probe.vive) use the same positions and read from neither end, the front, the back or both. One drops ordinary owners. The other must settle each `Pending` resource, including on allocation refusal. `compact_finish` closes the cursor before the survivors are drained.

Run `python3 bench/positioned-compaction/check.py --sanitize` from Core after building its public tools. The [oracle](check.py) checks exact native payload identities, release order, surviving contents, allocation attempts and final capacity. The allocator checks that the same backing is freed without resizing. Reference replays every outcome and digest. The source cases reject moving a borrowed backing, omitting a failure edge and dropping an unsettled resource.

The model's `startAt_contents`, `startAt_kept_size`, `startAt_next_split`, `finish_removed` and `startAt_extent` establish the abstract split and survivor order. `Reference.compactOpen_at` gives the exact slots on both exits and unchanged allocator memory. The native renderer, C compiler and allocator remain trusted. The bounds certificate for opening at zero does not cover other positions.

[`vector_remove`](../../std/vector_indexed.vive) opens at the selected index, takes the front resident and calls `compact_finish`.
