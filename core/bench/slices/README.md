# Read-only typed slices

A `T[]` in Surface (Core `slice<T>`) borrows a contiguous range of initialized elements. The vector and each element stay in their original allocations. A slice can coexist with overlapping slices of the same vector, including an element borrowed from another window. A live descendant keeps its source alive and prevents moving, resizing or writing the backing vector.

The two vector readers in [`std.slice`](../../std/slice.vive) take `&buffer<T>` because `Vector<T>` is a transparent alias for `buffer<T>`. They borrow its initialized prefix. Slice readers and [matching operations](../../std/slice_match.vive) can be imported without loading the vector growth and mutation procedures.

| Operation | Result |
|---|---|
| `vector_as_slice<T>` | Borrow the whole initialized vector. |
| `vector_slice<T>` | Borrow a half-open vector range through a vector reference. |
| `slice_sub<T>` | Borrow a half-open range relative to an existing slice. |
| `slice_get<T>` | Borrow the original element at an index relative to the slice. |
| `slice_first<T>`, `slice_last<T>` | Borrow an endpoint or refuse on empty input. |
| `slice_is_empty<T>` | Return `true` for an empty slice and `false` otherwise. |
| `slice_split_at<T>` | Return both windows at the split index, including empty endpoints. |
| `slice_split_first<T>`, `slice_split_last<T>` | Return an endpoint element and the remaining window. Empty input returns no outputs. |
| `slice_lower_bound<T>`, `slice_upper_bound<T>`, `slice_binary_search<T>` | Return a relative position in a sorted slice, including its length for an insertion after the last element. Binary search also returns a found word. |

The [library](../../std/slice.vive) uses `data[first..end]` to borrow a half-open range and `&data[index]` to borrow one resident. A return such as `return &data[0], data[1,data.len - 1]` lends both results from the same source. If the first borrow fails, the second bound is never evaluated.

The primitive `slice.open dst src start count` accepts a vector, a vector reference or another slice. It checks the range before computing an address. An empty range at the source end is valid. `slice.len` returns the size and `slice.get` opens a checked element loan. A procedure may return a slice or an element on either ordinary exit by naming an incoming reference or slice in its result declaration. The compiler tracks that source after the call. [Public operations](../../std/slice.vive) · [Search operations](../../std/slice_search.vive)

The reference evaluator uses the same `Span.project` model as word spans. Its theorems establish agreement between the unsigned guard and the mathematical bounds, pointwise confinement of projected reads, and recovery of a projected range from its stored endpoints. [Model and proofs](../../Vive/Core/Span.lean)

In the [checked client](trace.vive), `nested_item` returns `&src[start,count][index]`. The element still borrows `src` after the temporary window ends. `inverted_slice` publishes a window on the refusal exit, and `windows` reads the same element through three simultaneous loans. The caller then settles each `SliceDebt` explicitly.

The native tests compare nested subranges, splits and relative search results with a Python model. The allocator records the original backing address and every separately owned element through construction, refusal, settlement and unwind. The client also exercises an outstanding settlement obligation while multiple nested and overlapping windows exist. [Client](trace.vive) · [Native descriptor checks](audit.c)

From `core/`, run `lake build vive nativeC referenceCases`. The first command tests the native descriptor. The second repeats the checks with address and undefined-behavior sanitizers.

```sh
CC=clang python3 bench/slices/check.py
CC=gcc python3 bench/slices/check.py --sanitize
```

## Check a slice caller

From the repository root, run

```sh
./dev coverage core/tests/integration/tooling/slices.vive skip
```

In `exports[0].proofs.librarySemantics`, check the operation, assumptions
and Reference instruction bound. For a valid iterator on a slice of
length below $2^{64}$, `skip` borrows the item `n` steps from the back
and moves the iterator’s end to that index. If `n` is at least the
remaining count, the iterator becomes empty and the call refuses. `ignore_skip` always asks
for the last item, so it has no proof of advancing by `n`.

The same query works on a direct `&xs[i]` loan (`slice.get`) or
`xs[i]` copy (`slice.copy_at`). Both indices are relative to `xs`.
`picked` returns the copied pair in the first arm of its sum, or zero
in the second arm on a miss. Its `slice.get` claim describes the tags
and the payload. These names identify the effect proved for the caller,
even if it imports no library. See the [callers](../../tests/integration/tooling/slices.vive)
and the [sequence](../../Vive/Core/Reference/Library/Collection/Laws/Sequence.lean)
and [iterator](../../Vive/Core/Reference/Library/Collection/Laws/Iterator.lean) models.

## Find the fixture for a slice operation

| Operation | What to check |
| --- | --- |
| Walk from either end | [An element iterator](../slice-iter/README.md) yields individual references. [Windows](../slice-windows/README.md) overlap, and [chunks](../slice-chunks/README.md) partition the range. |
| Divide the input | [Predicate splits](../slice-split/README.md) omit separators. [Inclusive splits](../slice-split-inclusive/README.md) retain them. [Adjacent comparisons](../slice-chunk-by/README.md) identify runs. |
| Edit in place | A [resident visitor](../slice-edit/README.md) edits one place. A [paired range visitor](../slice-disjoint/README.md) receives disjoint regions and can preserve edits made before refusal. |
| Order the elements | [Sorting and rank selection](../slice-bound-sort/README.md) compare original owners and check the untouched sibling. |
| Construct an output | [Clone a slice](../slice-clone/README.md), [replace an existing slice](../clone-from-slice/README.md) or [join rows](../slice-join/README.md). Check which completed prefix survives a refused clone. |
| Work with external bytes | [Byte views](../byte-views/README.md) take byte offsets. [Word spans](../read-span/README.md) take word offsets. |

Use the [library coverage guide](../../std/coverage/SLICE.md) to match a Rust slice method to a checked Vive operation. For a fresh timing comparison, select a case in the [performance suite](../../../benchmarks/README.md).
