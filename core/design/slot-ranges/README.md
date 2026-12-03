# Which slots are live?

A slot take transfers a resident value to the caller. To predict its outcome, the caller needs the **positions** of the live values. Consider two arrays of capacity four, each with two live values. `·` denotes a vacant slot.

| Slots before | Take at index 1 | Slots after |
| --- | --- | --- |
| `[y, x, ·, ·]` | Returns `x` | `[y, ·, ·, ·]` |
| `[y, ·, x, ·]` | Refuses | `[y, ·, x, ·]` |

The [Lean example](Occupied.lean) executes both takes on the reference machine. `Describes cells live` states that the predicate `live(i)` holds exactly when `cells` contains a value at index `i`. A deque that wraps at the end of its backing can describe its live positions as two intervals. Taking the front element subtracts its position. `take_resident` identifies the returned payload, and `wrapped_front` applies the rule to the deque’s layout. [Deque implementation](../../std/owned_deque.vive) · [Core storage rules](../../spec/SPEC.md#vc-007)

## Sparse gap growth

The [sparse gap library](../../std/sparse_gap.vive) extends the allocation, then moves elements backward through the original index range. To open a gap of width `w`, it moves each occupied cell from `i` to `i + w`. Descending order makes room at the destination before the move. An existing hole causes the move to refuse, and the loop proceeds to the next index.

Three lemmas explain why both branches can advance.

1. `after_reserve` establishes the original layout with a vacant suffix.
2. `target_word` shows that the machine calculation `i + w` fits in the enlarged allocation without wrapping.
3. `sparse_gap_step` assumes the higher positions have already shifted. The destination is vacant **before** the move. A resident source moves its payload, leaving a hole at the source. A missing source refuses with the array and allocator intact. Both outcomes establish the layout needed at the next lower index.

These lemmas describe local steps of the reference interpreter. Applying them to an optimizer requires establishing the layout premise at the actual instruction. For native code, the chosen accesses also need to respect the backing allocation. [Optimizer design](../loop-optimizer.md)

## Check the proof

From `core/` after [building Core](../../README.md#try-it), run the following. Lean exits successfully when it has checked the layout lemmas, the two takes in the table and the refusal for a move onto its own source.

```sh
lake env lean design/slot-ranges/Occupied.lean
```
