# Appending binary heaps

`heap_append<T:key> heap donor` transfers every element into the first heap and leaves the donor usable and empty. If neither backing has room, it reserves once before moving the first element. A normal allocation refusal returns both original heaps. Empty receivers adopt the donor allocation directly. When just one backing can hold the result, that backing is used. When both or neither have room, the larger heap receives the smaller one.

Appending a small tail sifts its new positions up. When the tail exceeds one eighth of the base length, append rebuilds bottom-up. The heap's structural ordering includes all fields of an ordinary record. A language `resource` is outside the existing `key` bound. The owner fixture uses ordinary move-only records and checks the identity, contents and release order of every backing payload.

From `core/`, run `python3 bench/heap-append/check.py --sanitize`. The independent model checks 5,264 histories with 51 reference samples, including growth refusal, retry, shorter-but-reserved backings, partial construction, ties, both empty sides, and descending extraction. [Public operation](../../std/binary_heap.vive)
