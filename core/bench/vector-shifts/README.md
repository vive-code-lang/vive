# Indexed vector edits

`vector_insert` accepts every boundary from zero through the current length. Bounds are checked before growth, so an invalid index retains the allocation as well as its elements. A refused allocation returns the incoming element to the caller. `vector_remove` shifts the suffix and returns the original element. `vector_swap_remove` fills the hole from the last slot and takes constant time. All three accept resources that must be explicitly settled. [Vector library](../../std/owned_vector.vive)

`vector_insert_reserved` walks forward from the insertion point. Each exchange installs the incoming item and carries the displaced resident to the next slot. A final `buffer.put` appends the last resident to the reserved space. Ordered removal uses `compact.open` at the requested index and `compact.next` to transfer the selected owner to the caller. `compact_finish` moves the unread suffix into the vacancy and closes the cursor. Swap removal exchanges the selected and final slots, then takes the final owner. The Lean array model proves conservation for the specified edits. The native traces exercise the library procedures. [Library source](../../std/owned_vector.vive) · [Compaction](../../std/compaction.vive) · [Array model](../../Vive/Core/IndexedBuffer.lean)

The first two commands replay the original checker expectations. At Core `6110b259`, the sanitizer run stops at `borrow_insert` because the expected diagnostic is absent. Run from `core/` with the built tools to inspect that client and the separate loop and aggregate probes.

```sh
CC=clang python3 bench/vector-shifts/check.py
CC=gcc python3 bench/vector-shifts/check.py --sanitize
CC=clang python3 bench/vector-shifts/check_loops.py --sanitize
CC=clang python3 bench/vector-shifts/aggregate.py --sanitize
```

The 710 schedules cover empty, full and spare-capacity vectors, front, middle and end positions, out-of-range words, refused allocation, and retry. A test allocator forces every successful resize to relocate. The oracle checks the original allocation of each returned or drained two-word resource, release order and exactly-once settlement. The reference interpreter executes 68 of the same cases. Five scalar cases use equal index and payload values in distinct call slots, and five invalid programs exercise the checker.

The native emitter compiles the ordinary checked exchange/swap loops. Record and descriptor fields exchange individually, so a large aggregate temporary need not spill to the stack. The 30 nested-aggregate cases verify differing buffer/sparse lengths, capacities, resident identities, self-swaps and disposal. The previous adjacent-loop recognizer substituted a C bulk-move algorithm and has been removed. The 2,226 direct-loop cases still compare the final permutation, outcome and loop words with an independent oracle; 77 also run through the reference interpreter. Empty loops, short ranges, cursor/bound aliases, changed strides and entry into a loop body are included. Historical performance with the removed recognizer is not current-source performance. These are executable checks, not a native-refinement theorem.


[Field-wise lowering and native removal](fieldwise/README.md) recover most of the regression with actual Vive source and a general compiler improvement. Ordered edits remain 3–7% above Rust in that cohort. The earlier [ordinary-source report](source-loops/README.md) records the regression exposed by removing the C replacement; the [library-loop report](library-loops/README.md) uses the historical replacement.

## Native controls

The matched programs reserve a contiguous vector, fill it with records containing two independently allocated word pairs and a scalar tag, perform up to 64 edits, and fold every word in the final order while draining. Ordered edits remove an element and reinsert it at a second position. Swap edits remove an element by moving the tail into its place and push it back. Each runs at the front or at permuted positions on both vector sizes. The Python oracle computes the expected sequence independently. [Vive workload](workload.vive) · [Rust control](controls.rs) · [C++ control](controls.cpp)

The dual-owner fixture separately checks 480 allocation histories, including refusal at each allocation, partial construction, ordered and swap removal, and the release of both original pointers in each surviving record. Twenty-six cases also run in the reference interpreter.

```sh
CC=clang python3 bench/vector-shifts/check_wide.py
CC=gcc python3 bench/vector-shifts/check_wide.py --sanitize
CC=clang CXX=clang++ RUSTC=rustc python3 bench/vector-shifts/measure.py \
  --out /tmp/vive-vector-shifts --source-revision "$(git rev-parse HEAD)" --cpu 30
```
