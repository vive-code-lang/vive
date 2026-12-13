# Appending binary heaps

[`heap_append(edit heap, edit donor)?`](append.vive) transfers every element into the first heap and leaves the donor usable and empty. If neither backing has room, it reserves once before moving the first element. A normal allocation refusal returns both original heaps. Empty receivers adopt the donor allocation directly. When just one backing can hold the result, that backing is used. When both or neither have room, the larger heap receives the smaller one.

Appending a small tail sifts its new positions up. When the tail exceeds one eighth of the base length, append rebuilds bottom-up. The heap's structural ordering includes all fields of an ordinary record. A language `resource` is outside the existing `key` bound. The owner fixture uses ordinary move-only records and checks the identity, contents and release order of every backing payload.

From `core/`, run `python3 bench/heap-append/check.py --sanitize`. The native driver and reference interpreter check all 5,264 [histories](custody.vive) against an independent model, including growth refusal, retry, shorter-but-reserved backings, partial construction, ties, both empty sides, and descending extraction. [Public operation](../../std/binary_heap.vive)

## Lifecycle comparison

The [word and owner clients](workload.vive) construct two heaps from vectors, append, extract the largest 16 keys and destroy both backings and all remaining values. Modes split the total equally, give the donor 1/64 of the input, give the receiver 1/64, or repeat the latter with capacity for the whole result already in the receiver. The Rust control calls `BinaryHeap::append`. The C++ control uses vector insertion and `std::make_heap`. The previous Vive control composes public donor pop and receiver push. All four implementations use the same keys, split, initial capacities, observations and destruction.

From `core/`, use `python3 bench/heap-append/measure.py --out RESULTS --previous-core PRIOR_CORE --previous-revision PRIOR --source-revision CURRENT --cpu CPU --target-ms 180`. Omitting `--cpu` builds the controls and runs digest and allocator checks. Each calibrated cell uses the same repetition count for every arm and retains all 24 orderings.
