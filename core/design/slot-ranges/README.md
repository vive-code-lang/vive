# Which slots are live?

A library can describe the live positions of one backing array with a predicate on indices. A wrapped deque describes two runs. Taking an element out for an open entry subtracts that position from the predicate. A sparse table can have holes anywhere. The same transfer rule applies to all three layouts. [Lean proof](Occupied.lean)

Two equal-capacity arrays can contain the same number of owners and still disagree about a particular index. The proof executes a take on both. One returns the original value, and the other refuses with the entire frame and allocation state intact.

## Sparse gap growth

The [gap library](../../std/sparse_gap.vive) grows the allocation, then walks backward. An untouched cell at position `i` moves to `i + width` if it is live. When it was already a hole, the move refuses and the library advances to the next cell.

`after_reserve` describes the actual reference array extension. `target_word` proves that the library's machine-word addition cannot wrap on this path. `sparse_gap_step` runs the reference machine's same-backing move and proves that its destination is vacant on **both** outcomes. Checking source occupancy still matters for an arbitrary sparse input. On success the machine transfers the original payload and updates exactly two positions. On refusal the array and allocator state stay unchanged.

The [deque library](../../std/owned_deque.vive) exercises the other direction. `take_resident` returns the exact element and describes the hole it leaves. `wrapped_front` applies this rule to a physical suffix and prefix. It assumes the library established that layout. The file also proves that a move onto its own source always refuses.

The proofs cover the existing reference operations in the indicated local frames. Compiler admission from general control flow and selection of native accesses require separate proofs. Check the file from `core/` after building the reference interpreter.

```sh
lake env lean design/slot-ranges/Occupied.lean
```
