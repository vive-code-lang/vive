# Borrowed byte order

The standard library compares two borrowed byte strings without allocating. It returns 0 for less, 1 for equal, and 2 for greater. DefraDB imports the procedure to choose the smaller of two conflicting document IDs. [Standard procedure](../../std/byte_order.vive) · [DefraDB client](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/unique_index/compare.vive)

Lean proves that two eight-byte big-endian reads in the reference machine compare in address order. It also proves that a cursor increment fitting the remaining length stays within bounds and cannot wrap. The executable check runs the source procedure against Lean’s list ordering, including empty inputs, proper prefixes ending in zero and a first difference at every position in the tested lengths. It checks both input views and allocation counts. [Proofs](WordOrder.lean) · [Executable cases](Reference.lean)

Two DefraDB studies compared scanned queries with indexed controls using the same pagination integration. The report includes executable sizes and the per-server medians used in the comparisons. [DefraDB results](https://github.com/vive-code-lang/defradb/blob/main/ports/defradb/bench/page_comparison/README.md)

From `core/`, run

```sh
lake build nativeC Vive.Core.CopyBytes.Fields
lake env lean bench/byte-order/WordOrder.lean
lake env lean --run bench/byte-order/Reference.lean
lake exe nativeC export std/byte_order.vive byte_compare vive_byte_compare
```
