-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.IndexedSort.Capture

/-!
# VC-007 · Sorting an exclusive object view

`certifyWords files root` checks a captured forwarding client and the
selected specialization of `core/std/view_sort.vive`. On any backed
view of 64-bit words with a word-sized element count, `Capture.orderedWords`
gives total correctness of the expanded source and the actual callable
Reference result with sufficient fuel. The worker returns the original
descriptor and a nondecreasing sequence of unsigned words. The returned
elements are a permutation of the input, with an inverse index map.
Memory effects are confined to that view. The [client](../../checks/IndexedSort.lean)
replays the source reader on the imported library.

For a different element type, `Sorter` takes a proof of the generated
three-way comparator over references to successfully decoded elements.
`Workers.run` discharges both element accessors through their actual
instructions and the [object storage law](../Objects.lean). An empty or
singleton view completes immediately. A larger view completes exactly
when all its elements can be decoded. A refusal preserves the positions
of malformed elements and may leave earlier successful exchanges
visible. Both outcomes retain a permutation of the complete elements.
`Capture.opened` also checks the size and alignment preflight of a
caller taking a mutable byte window and an element count.

`Kernel.run` composes proofs of the selected control workers. Small
ranges use insertion. A direction scan on a larger range can finish
or reverse it. The repair pass charges at most `8 + (n-1)/16`
exchanges. If it exhausts its credit, the initial partition depth is
`2 * Nat.log2 n`, at most 126. `Pivot.run` selects a median of three
original indices. `Partition.run` proves the ordering properties of all
three groups, including the equal interval. `Quick.run` orders either
side at any initial depth, including the heap fallback. The proof uses
the instruction shapes checked by the reader and the Reference memory
model. Native emission and the total comparison cost are further
obligations.
-/
