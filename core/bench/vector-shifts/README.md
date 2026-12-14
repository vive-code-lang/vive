# Indexed vector edits

`vector_insert` accepts every boundary from zero through the current length. Bounds are checked before growth, so an invalid index retains the allocation as well as its elements. A refused allocation returns the incoming element to the caller. `vector_remove` shifts the suffix and returns the original element. `vector_swap_remove` fills the hole from the last slot and takes constant time. All three accept resources that must be explicitly settled. [Vector library](../../std/owned_vector.vive)

`vector_insert_reserved` walks forward from the insertion point. Each exchange installs the incoming item and carries the displaced resident to the next slot. A final `buffer.put` appends the last resident to the reserved space. Ordered removal uses `compact.open` at the requested index and `compact.next` to transfer the selected owner to the caller. `compact_finish` moves the unread suffix into the vacancy and closes the cursor. Swap removal exchanges the selected and final slots, then takes the final owner. The Lean array model proves conservation for the specified edits. The native traces exercise the library procedures. [Library source](../../std/owned_vector.vive) · [Compaction](../../std/compaction.vive) · [Array model](../../Vive/Core/IndexedBuffer.lean)

In [the typed custody probe](shift.vive), `insert` retries with the
same mandatory owner after refused growth. The [record workload](workload.vive)
passes the removed record directly to insertion or push. A failed
transfer disposes of both allocations in that temporary.

Run these checks from `core/` with the built tools. The borrower in the refusal test keeps its loan through the insertion call.

```sh
CC=clang python3 bench/vector-shifts/check.py
CC=gcc python3 bench/vector-shifts/check.py --sanitize
CC=clang python3 bench/vector-shifts/check_loops.py --sanitize
CC=clang python3 bench/vector-shifts/aggregate.py --sanitize
```

The 710 schedules cover empty, full and spare-capacity vectors, front, middle and end positions, out-of-range words, refused allocation, and retry. A test allocator forces every successful resize to relocate. The oracle checks the original allocation of each returned or drained two-word resource, release order and exactly-once settlement. Reference checks the status and result on every schedule using the same allocation refusals. Five scalar cases in both runners use the same value as the index and the payload. Five typed invalid clients cover live loans, an occupied destination and the wrong element type.

The native planner recognizes the ascending carried exchange in the checked loop.
For a complete nonempty interval it emits an overlapping move and publishes the
last resident in the carrier. The [Reference history theorem](../../Vive/Core/Optimize/ExchangeRunsProof.lean)
identifies all the resulting slots. Individual swaps and exchanges transfer record
and descriptor fields separately. The 30 nested exchanges and five removals in [aggregate.py](aggregate.py) verify differing
buffer and sparse storage lengths, capacities, resident identities, self-swaps and
disposal. The driver also refuses each setup allocation in turn. There
are 29 allocation attempts in the exchange and swap setup and 21 in
the removal setup. Native checks the identity of each released owner.
Reference verifies the outcomes and the number of allocation attempts.

Native and Reference replay all 2,226 direct-loop cases. They compare
the final permutation, outcome and loop words with an independent oracle.
The cases cover empty loops, short ranges, cursor and bound aliases, changed
strides and entry into a loop body.

The proofs describe the Reference machine. The native tests also check
physical allocation identities. The measurements below apply to the
revisions named in their reports.

[Field-wise lowering and native removal](fieldwise/README.md) recover most of the regression with actual Vive source and a general compiler improvement. Ordered edits remain 3–7% above Rust in that cohort. The earlier [ordinary-source report](source-loops/README.md) records the regression exposed by removing the C replacement; the [library-loop report](library-loops/README.md) uses the historical replacement.

## Native controls

The matched programs reserve a contiguous vector, fill it with records containing two independently allocated word pairs and a scalar tag, perform up to 64 edits, and fold every word in the final order while draining. Ordered edits remove an element and reinsert it at a second position. Swap edits remove an element by moving the tail into its place and push it back. Each runs at the front or at permuted positions on both vector sizes. The Python oracle computes the expected sequence independently. [Vive workload](workload.vive) · [Rust control](controls.rs) · [C++ control](controls.cpp)

The dual-owner fixture separately checks 480 allocation histories, including refusal at each allocation, partial construction, ordered and swap removal, and the release of both original pointers in each surviving record. Reference replays both edit operations across the same 480 histories.

```sh
CC=clang python3 bench/vector-shifts/check_wide.py
CC=gcc python3 bench/vector-shifts/check_wide.py --sanitize
CC=clang CXX=clang++ RUSTC=rustc python3 bench/vector-shifts/measure.py \
  --out /tmp/vive-vector-shifts --source-revision "$(git rev-parse HEAD)" --cpu 30
```
