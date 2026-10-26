# Read-only typed slices

A `slice<T>` borrows a contiguous range of initialized elements. The vector and each element stay in their original allocations. A slice can coexist with overlapping slices of the same vector, including an element borrowed from another window. A live descendant keeps its source alive and prevents moving, resizing or writing the backing vector.

| Operation | Result |
|---|---|
| `vector_slice<T>` | Borrow a half-open vector range through a vector reference. |
| `slice_sub<T>` | Borrow a half-open range relative to an existing slice. |
| `slice_get<T>` | Borrow the original element at an index relative to the slice. |
| `slice_split_at<T>` | Return both windows at the split index, including empty endpoints. |
| `slice_split_first<T>`, `slice_split_last<T>` | Return an endpoint element and the remaining window. Empty input returns no outputs. |
| `slice_lower_bound<T>`, `slice_upper_bound<T>`, `slice_binary_search<T>` | Return a relative position in a sorted slice, including its length for an insertion after the last element. Binary search also returns a found word. |

The primitive `slice.open dst src start count` accepts a vector, a vector reference or another slice. It checks the range before computing an address. An empty range at the source end is valid. `slice.len` returns the size and `slice.get` opens a checked element loan. A procedure may return a slice or an element on either ordinary exit by naming an incoming reference or slice in its result declaration. The compiler tracks that source after the call. [Public operations](../../std/slice.vive) · [Search operations](../../std/slice_search.vive)

The reference evaluator uses the same `Span.project` model as word spans. Its theorems establish agreement between the unsigned guard and the mathematical bounds, pointwise confinement of projected reads, and recovery of a projected range from its stored endpoints. [Model and proofs](../../Vive/Values/Span.lean)

The native tests compare nested subranges, splits and relative search results with a Python model. The allocator records the original backing address and every separately owned element through construction, refusal, settlement and unwind. The client also exercises an outstanding settlement obligation while multiple nested and overlapping windows exist. [Client](trace.vive) · [Native descriptor checks](audit.c)

```sh
CC=clang python3 bench/slices/check.py
CC=gcc python3 bench/slices/check.py --sanitize
```
