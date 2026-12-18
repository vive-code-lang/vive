# Borrowed byte order

The standard library compares two borrowed byte strings without allocating. It returns 0 for less, 1 for equal, and 2 for greater. DefraDB imports the procedure to choose the smaller of two conflicting document IDs. [Standard procedure](../../std/byte_order.vive) · [DefraDB client](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/unique_index/compare.vive)

For two views of length less than 2⁶⁴, Lean proves that `byte_compare` returns their unsigned lexicographic order and preserves the views and memory. It borrows the common-length prefixes. The [worker proof](../../Vive/Core/Reference/Library/Bytes/Order/Compare.lean) covers paired big-endian reads, an overlapping final word and a byte loop. If the prefixes match, the shorter view sorts first.

`byte_equal` returns `true` when the lengths and bytes match. Its [proof](../../Vive/Core/Reference/Library/Bytes/Order/Guard/Loop.lean) uses the same [first-difference specification](../../Vive/Core/Reference/Library/Bytes/Order/Model.lean). Use `if byte_equal(a, b)` directly. [`byte_rows_equal`](../../std/primitives.md) also returns a Boolean. To pass either result to a generic worker specialized for `word`, wrap the call in `word(...)`. The C export wrappers still write 0 or 1 through a `uint64_t *` result slot. From the repository root, check `librarySemantics` for rule S-LIBRARY-042 and `renderedViews` for the emitted C of `byte_equal`.

```sh
./vive coverage core/std/byte_order.vive byte_compare
./vive coverage core/std/byte_order.vive byte_equal
```

The executable check runs the source procedure against Lean’s list ordering, including empty inputs, proper prefixes ending in zero and a first difference at every position in the tested lengths. It checks both input views and allocation counts. [Word-order theorem](../../Vive/Core/Reference/Library/Bytes/Order/Word.lean) · [Executable cases](Reference.lean)

Two DefraDB studies compared scanned queries with indexed controls using the same pagination integration. The report includes executable sizes and the per-server medians used in the comparisons. [DefraDB results](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/bench/page_comparison/README.md)

From `core/`, run

```sh
lake build nativeC Vive.Core.Reference.Library.Bytes.Order.Read
lake env lean bench/byte-order/WordOrder.lean
lake env lean --run bench/byte-order/Reference.lean
lake exe nativeC export std/byte_order.vive byte_compare vive_byte_compare
```
