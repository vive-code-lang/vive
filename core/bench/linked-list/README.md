# Linked-list checks

[Release timings and allocations](RESULTS.md)

Build the Core tools and run from `core/`.

```sh
CC=clang python3 bench/linked-list/check.py
CC=gcc python3 bench/linked-list/check.py --sanitize
CC=clang python3 bench/linked-list/check_custody.py
CC=gcc python3 bench/linked-list/check_custody.py --sanitize
CC=gcc python3 bench/linked-list/into_check.py --sanitize
```

The sequence oracle checks the [operation client](history.vive) on 37,219 edits across 122 histories. Each operation reports success or refusal, the removed or replaced value and the item at the cursor. Every history ends with the full forward and reverse order of both lists. The corpus includes every prefix of a mixed editing sequence, twelve random seeds, repeated growth, removal of every node, reuse, append and split.

The [custody client](custody.vive) uses elements that require explicit settlement. All successful resizes relocate. Seventy-six schedules track the original payload allocations through refused insert, split and append, retry with the same objects, visit closure and destruction. They include split indices on both sides of the midpoint, preserving either original arena as appropriate. Python predicts each released allocation and the exact status/digest. The reference interpreter separately runs the same denial schedule. The checker also rejects dropping a list that contains unsettled resources and reusing a cursor while its value is held by a visit. [Public operations and costs](../../std/linked-list.md)

The [consuming iterator](into.vive) and [direct pops](direct_pops.vive) follow the [same plan](../deque-iteration/end_history.vive) from both ends. [The check](into_check.py) compares allocation attempts and disposal order under refusal, then checks successful digests against Rust and samples Reference outcomes.

## Performance controls

[`list_ends`](list_ends.vive) inserts `n` two-word owning payloads, alternates front and back for `n/2` removals, refills to `n`, visits and mutates every payload, then drains the list. Mode 0 always inserts at the back and traverses forward. Mode 1 inserts odd IDs at the front and traverses backward. Rust uses `std::collections::LinkedList<Box<[u64]>>` and C++ uses `std::list` with move-only heap payloads.

[`list_transfer`](list_transfer.vive) performs three split-and-append rotations on a list of `n` owning payloads. Mode 0 splits at one quarter and mode 1 at three quarters. Every rotation observes the new front. Finally, all payloads are removed and observed. Rust uses `split_off` and `append`; C++ seeks from the nearer end and uses a same-list range splice. The Vive implementation moves elements between independent arenas. The clock includes initial construction and final destruction in all three programs.

```sh
CC=clang CXX=clang++ RUSTC=rustc python3 bench/linked-list/measure.py \
  --out /tmp/vive-linked-list --source-revision "$(git rev-parse HEAD)" --cpu 30
```

The [shared payload code](payload.vive) also supplies the [iterator workload](list_iterate.vive). The ordered and linked-list harnesses share the same clock, compile settings, audit and matched block schedule. Each timing sample contains four complete lifecycles. The Python deque oracle checks every timed digest, and the untimed glibc audit verifies the expected two-word physical allocation count and balanced frees.

The operation oracle checks each current resident through a shared cursor and reads both list ends for all four final snapshots. The resource fixture reads the current node with outstanding settlement obligations, then opens the same visit to verify its original payload. [Edit histories](history.vive) · [Resource client](custody.vive)

## Clearing original owners

`check_clear.py` compares the [clear client](clear.vive) with Rust 1.88 `LinkedList` over mixed front/back insertion, holes, repeated clear and refill. Each Rust boxed item logs its drop. Vive’s native allocator logs the corresponding original allocation number, byte size and payload. Source `7fcce6efc` passed 64 ordinary histories and all 1,360 injected allocation refusals in release and fatal sanitizer builds. The two arms returned the same 21,160 release events. Reference reproduced 110 complete outcomes. The checker, Reference and native export all rejected the mandatory-disposal element at the `list_clear` call.

`profile_clear.py` measures only the clear operation on two-word owners. At `1393dad82` with the normal `08a315448` compiler, clearing 255 entries used 37,355 Vive instructions and 60,047 Rust instructions. At 1,023 entries the counts were 150,251 and 241,295. Both the sequential arena and mixed-end, previously refilled arena gave those counts. Empty lists used 14 and 15 instructions. Setup, result inspection and container destruction are outside the region.
