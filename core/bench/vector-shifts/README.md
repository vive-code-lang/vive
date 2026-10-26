# Indexed vector edits

`vector_insert` accepts every boundary from zero through the current length. Bounds are checked before growth, so an invalid index retains the allocation as well as its elements. A refused allocation returns the incoming element to the caller. `vector_remove` shifts the suffix and returns the original element. `vector_swap_remove` fills the hole from the last slot and takes constant time. All three accept resources that must be explicitly settled. [Vector library](../../std/owned_vector.vive)

The lower-level `buffer.insert` requires spare capacity. The checker transfers the operand only on success. Removing into an occupied output and mutating through a live buffer reference are rejected. The [Lean model](../../Vive/Values/IndexedBuffer.lean) proves that the updated prefix and transferred element account for the original elements. Native code copies the full concrete element and moves the overlapping live suffix. Bytes beyond a shortened prefix carry no disposal obligation. [Native helpers](../../runtime/values.h)

Run from `core/` with the built tools available.

```sh
CC=clang python3 bench/vector-shifts/check.py
CC=gcc python3 bench/vector-shifts/check.py --sanitize
```

The 710 schedules cover empty, full and spare-capacity vectors, front, middle and end positions, out-of-range words, refused allocation, and retry. A test allocator forces every successful resize to relocate. The oracle checks the original allocation of each returned or drained two-word resource, release order and exactly-once settlement. The reference interpreter executes 68 of the same cases. Five scalar cases exercise using a word as both insertion index and incoming element, and five invalid programs exercise the checker.
