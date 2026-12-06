# Borrowed byte order

The standard library compares two borrowed byte strings without allocating. It returns 0 for less, 1 for equal, and 2 for greater. DefraDB imports the procedure to choose the smaller of two conflicting document IDs. [Standard procedure](../../std/byte_order.vive) · [DefraDB client](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/unique_index/compare.vive)

For two views of length less than 2⁶⁴, Lean proves that the selected comparison procedure returns their unsigned lexicographic order and preserves both views and the entire memory. The proof follows the unrolled big-endian reads, overlapping final word and scalar tails through the call that borrows both prefixes. The `byte_equal` procedure compares the views directly. It returns 1 for equal lengths and identical bytes, or 0 otherwise. Its [proof](../../Vive/Core/Reference/Library/Bytes/Order/Guard/Loop.lean) connects this test to the same ordering. The Surface `compare` and `equal` certificates transfer both results to the supplied source and serial Reference execution. [First-difference specification](../../Vive/Core/Reference/Library/Bytes/Order/Model.lean) · [Selected worker](../../Vive/Core/Reference/Library/Bytes/Order/Compare.lean) · [Public certificates](../../../proofs/lean/ViveProofs/Libraries/Bytes.lean)

The executable check runs the source procedure against Lean’s list ordering, including empty inputs, proper prefixes ending in zero and a first difference at every position in the tested lengths. It checks both input views and allocation counts. [Word-order theorem](../../Vive/Core/Reference/Library/Bytes/Order/Word.lean) · [Executable cases](Reference.lean)

Two DefraDB studies compared scanned queries with indexed controls using the same pagination integration. The report includes executable sizes and the per-server medians used in the comparisons. [DefraDB results](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/bench/page_comparison/README.md)

From `core/`, run

```sh
lake build nativeC Vive.Core.Reference.Library.Bytes.Order.Read
lake env lean bench/byte-order/WordOrder.lean
lake env lean --run bench/byte-order/Reference.lean
lake exe nativeC export std/byte_order.vive byte_compare vive_byte_compare
```
