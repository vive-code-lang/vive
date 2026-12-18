# Generic slice methods

Use a shared `slice<T>` to read elements and keep references into the original storage. To edit a range, lend a `mutslice<T>` to a callback. The caller regains the range when the callback returns, including on refusal. For a traversal that spans several calls, an owning cursor can hold the buffer until you close it. [Core reference rules](../../spec/SPEC.md#validity-and-references) · [Library coverage](../COVERAGE.md) · [Rust method inventory](#rust-188-method-inventory)

## Start with an empty slice

Import [`acquire.vive`](../acquire.vive). Use `expand EmptySlice row u32`
to declare a local `row:slice<u32>` of length zero. Drop that loan
before assigning a new one. In [`latest`](../../tests/integration/object_views/access.vive),
zero iterations leave the slice empty. Each iteration replaces it
with a view of one element, without copying that element.

The fragment lends a private one-element array to the slice. Its element must be copyable and admit [`..0`](../../../surface/SYNTAX.md#read-both-exits-of-a-procedure).
It allocates no heap storage. If you have an array, buffer or slice
of the right type, `slice.open row source 0 0 ?` borrows directly
from it. An empty slice still has a lender.

## Edit two ranges and recover the buffer

After [building Core](../../README.md#try-it), run the partial-edit example from the repository root.

```sh
./core/.lake/build/bin/vive run core/spec/examples/storage-lexical-split.vive
```

The example splits `[10, 20, 30]` at index 1. The left child contains `[10]` and the right child contains `[20, 30]`. Exchanging left index 0 with `100` gives the caller the displaced `10`. Right index 2 is past the end of its child, so the second exchange refuses and the caller keeps its incoming `200`. The callback returns the buffer with the first edit in place. The program checks both replacement slots and the first buffer element before reporting `{"status":"ok","result":1}`. [Example](../../spec/examples/storage-lexical-split.vive) · [Expected result](../../../docs/spec/compatibility.json)

| To edit | Use | What the visitor receives |
| --- | --- | --- |
| One range | `visit(edit data[lo..hi])` | One leading `mutslice<T>` over the selected residents of a live buffer or child. [Bounds and refusal](../../spec/SPEC.md#editing-and-forwarding-a-mutable-child) |
| Two halves at a cut | `visit(edit data[..cut], edit data[cut..])` | One `split.call` lends both children. A second split measures its cut from the selected child's start. `slice.swap`, `slice_reverse_mut` and rotations operate within that child. [Child operations](../mutable_slice.vive) · [Swap checks](../../bench/typed-slice-loans/lexical/check_swap.py) · [Nested splits and rotation](../../bench/typed-slice-loans/lexical/README.md#nested-splits-and-rotation) |
| An endpoint and the rest | `slice_split_first_mut`, `slice_split_last_mut` | The singleton first, then the remainder. The visitor can exchange values in both. [Owning example](../../bench/typed-slice-loans/lexical/end_exchanges.vive) |
| Two ranges for a named visitor | `visit(edit data[a..b], edit data[c..d])` | Two leading children of the same parent, in argument order. [Bounds and refusal](../../spec/SPEC.md#editing-and-forwarding-a-mutable-child) |
| Two disjoint ranges or indices for a policy | `slice_get_disjoint_mut` and its inclusive and index variants | Bounds and indices are read-only word inputs. The callback receives two children in request order. Invalid bounds or overlap refuse before it runs. [Implementation](../slice_disjoint_mut.vive) · [Checks and costs](../../bench/slice-disjoint/README.md) |
| One element at a time | `slice_first_mut`, `slice_last_mut`, `slice_get_mut`, `slice_iter_mut` | The original element for a scoped edit. A forward or reverse walk puts the edited element back before propagating a refusal. [Element visits](../../bench/slice-edit/README.md) |

Pass indices, bounds, chunk widths, split limits and rotation amounts as read-only words. For example, [`try slice_visit_mut_range(edit data, state.index, count, edit state)`](../slice_visit_mut.vive) reads the starting index before calling `visit_mut_chunk`. Invalid bounds leave the state unchanged. If the visitor edits the state and then refuses, those edits remain visible.

For repeated takes from one end, `slice_split_off_mut` lends the requested range and keeps the rest in the cursor. Invalid bounds preserve the remainder. A valid empty range still calls the visitor. The endpoint forms take a single element. Closing returns the whole buffer and the bounds of the remainder. [Implementation](../slice_take_mut.vive) · [Range checks](../../bench/slice-split/mutable/README.md#one-sided-mutable-ranges)

## Keep a reference while advancing a cursor

`slice_iter` traverses a shared slice from either end. Elements and the unread suffix borrow the original slice descriptor, so they can outlive the cursor. The held-element example drops the cursor, reads a field through the yielded reference, then ends the borrow before releasing the owners. Matching works the same way. For example, `slice_strip_prefix` returns a subslice of the haystack. [Iterator](../slice_iter.vive) · [Held element](../../bench/slice-iter/held.vive) · [Iterator checks](../../bench/slice-iter/README.md) · [Matching checks](../../bench/slice-match/README.md)

## Choose windows, chunks or indexed rows

- Use shared windows for overlapping intervals and chunks for consecutive pieces. Both traverse from either end without copying. Exact chunks expose the short remainder separately. A zero traversal width takes the ordinary refusal exit. [Windows](../../bench/slice-windows/README.md) · [Chunks](../../bench/slice-chunks/README.md)
- To edit one range, bind `visit_mut_chunk<P,T>` from [std.slice_visit_mut](../slice_visit_mut.vive). Call `slice_visit_mut_range` on a buffer or `slice_visit_mut_child_range` on a mutable child. Both lend the requested range and return the visitor state on either exit. The [chunk cursors](../slice_chunks_mut.vive) export the same three names. [Two bound visitors](../../bench/slice-chunks/mutable/binding.vive)
- A mutable chunk cursor holds the buffer, reports its exact remaining count and lends one chunk per visit from either end. Taking the exact remainder consumes the cursor and returns the buffer, including edits made before a visitor refused. [Mutable chunks](../../bench/slice-chunks/mutable/README.md)
- To access a row by index, use `slice_as_chunks` with a runtime width. For five elements and width two, `slice_as_rchunks` puts the single leftover element at the front and keeps both full rows in source order. The mutable visitor borrows the rows and remainder together and may revisit a row. [Row views](../slice_chunk_rows.vive) · [Examples and Rust comparisons](../../bench/slice-chunks/rows/README.md)
- To visit just the first or last chunk of a mutable child, the endpoint operations accept width zero and visit an empty chunk. Excess width refuses before the visit. Their split variants lend the chunk and its complement in source order. [Implementation](../slice_chunks_mut.vive) · [Endpoint checks](../../bench/slice-chunks/mutable/README.md#first-and-last-chunks)

## Split on a separator or group neighbors

For a shared split, the caller inspects each borrowed probe and returns a predicate answer. Unbounded splitters can alternate ends. Count-limited splitters yield the final remainder without testing it. Inclusive splitting keeps the separator at the end of its piece. Forward traversal tests the last element. Reverse traversal starts one element earlier because the last element already belongs to the piece being returned. An empty inclusive input yields no pieces. [Predicate splits](../../bench/slice-split/README.md) · [Inclusive implementation](../slice_split_inclusive.vive) · [Rust comparison](../../bench/slice-split-inclusive/stock.rs)

Mutable split cursors own the buffer and predicate. Each step lends one piece and returns the visitor on both exits. Predicate refusal preserves the unread interval and the updated predicate state. A bounded cursor spends one attempt even when its predicate refuses. Closing returns the buffer and predicate. [Implementation](../slice_split_mut.vive) · [Five mutable split variants](../../bench/slice-split/mutable/README.md)

`slice_chunk_by` passes neighboring elements to its predicate in left-to-right order even when scanning backward. Shared groups stay usable while the cursor advances. To check sortedness with a stateful boolean predicate, accept empty input or check whether the first forward group covers the slice. For mutable groups, an owning cursor can alternate ends and a nested child can visit forward or backward. Predicate refusal preserves the unread range. Visitor refusal consumes the group and retains the edits. [Shared groups](../slice_chunk_by.vive) · [Held references](../../bench/slice-chunk-by/held.vive) · [Rust comparison](../../bench/slice-chunk-by/stock.rs) · [Mutable groups](../slice_chunk_by_mut.vive) · [Refusal checks](../../bench/slice-chunk-by/README.md#mutable-groups)

## Search, sort or select by rank

For binary search, compare the probed element or its projected key with the target in the caller. For a partition point, answer each probe with the predicate result. The checks compare the sequence of probes and the final position with Rust 1.88. [Search implementation](../slice_search_by.vive) · [Comparison cases](../../bench/slice-search-by/check.py)

For a mutable child, `slice_sort`, `slice_sort_unstable` and `slice_select_nth_unstable` use the element type's declared order. A key can exclude fields whose ownership still moves with the whole element. The `_by` forms accept a policy whose comparison borrows two elements and returns `Ordering`. End any shared view of a child before writing to it. [Declared order](../slice_natural_order.vive) · [Shared sortedness](../slice_order_by.vive) · [Ordering checks](../../bench/slice-bound-sort/README.md)

`slice_is_sorted_by(&policy, data)` returns a `bool` you can use in a condition. An empty slice is sorted without a call to the policy. If a comparison refuses, the test refuses too. To select a word worker, pass `word(slice_is_sorted_by(&policy, data))`. The [key search example](../tests/collections/slice_keys.vive) tests both ascending and descending order.

For a borrowed `mutview<T>`, import [view_sort.vive](../view_sort.vive)
and call `view_sort_unstable(rows)`. It compares the declared order
and swaps whole values without allocating a buffer. It detects ordered and reversed
ranges, probes insertion and partitions mixed ranges with a heapsort fallback. Worst-case work is
O(n log n). A refused read can leave an earlier permutation in place.

- `view_swap_at(rows a b)` and `view_median_index(rows a b c)` take read-only word indices. Positions may repeat. The swap validates both records before writing. The median breaks ties in argument order.
- The [order policy](../order_policy.vive) reads its word inputs without changing them. `try order_small_partition(width)` succeeds for widths up to 16. `order_repair_credit(progress)` returns 8 plus one for each complete group of 16 positions scanned.
- The [policy comparisons](../slice_child_order.vive) `slice_order_code_at` and `slice_view_order_code_at` read both indices as words. The same index can name both elements.
- Rank selection takes a read-only word and leaves the pivot at the requested child-relative position and keeps the sibling intact. An invalid rank refuses before an edit. A comparator refusal can follow earlier swaps, but every original element remains in the child. [Selection](../slice_unstable_by.vive) · [Ownership checks](../../bench/slice-bound-sort/check_select_owners.py)
- Stable comparator sorting recognizes ascending and strictly descending runs. For mixed runs it can merge indices and then permute elements. If scratch allocation fails, it merges in place. Equal keys retain encounter order on success and comparator refusal. [Stable sort](../slice_stable_by.vive) · [Comparison checks](../../bench/slice-bound-sort/README.md#stable-comparator-sorting)
- `slice_sort_by_cached_key` projects each key at most once. The `_with_settlement` form settles every acquired key, including after a settlement refuses. Projection, allocation and settlement finish before the original elements move. [Cached keys](../slice_stable_by.vive) · [Allocation and settlement checks](../../bench/slice-bound-sort/check_cached_owners.py)

## Clone, join or transfer storage

Cloning from a shared slice requires an equal-length destination. The vector cursor hands back each displaced element for settlement. The mutable-child provider can reuse the destination slot's allocation. Interruption retains the completed prefix. Use separate storage for the source. The recorded checks at `8cb65a78` also rejected a source borrowed from a disjoint sibling of the destination. [Vector cursor](../slice_clone.vive) · [Child provider](../slice_clone_by.vive) · [Loan checks](../../bench/clone-from-slice/README.md)

`slice_concat` and `slice_join` produce a vector from a shared slice of owned vectors. Joining inserts the borrowed separator between rows, including empty rows. The generic caller supplies each clone and can recover the completed prefix on interruption. A word provider supplies the copies directly. To transfer an owned boxed slice into a vector, use `boxed_slice_into_vec`. It keeps the allocation and sets capacity to the slice length. [Join provider](../slice_join.vive) · [Join checks](../../bench/slice-join/README.md) · [Boxed-slice conversion](../../bench/boxed-slice/README.md)

## Rust 1.88 method inventory

The TSV maps 109 stable inherent methods on generic Rust `[T]` to the Vive revisions recorded in its `vive_source` column. It covers the core and alloc slice modules, including the deprecated `connect` alias. Type-specific, trait and iterator-object methods sit outside this count. Look up a Rust method in `rust_method`, read `scope` for the supported behavior, then follow `vive_definitions` at the listed revision. [Method table](rust-slice-1.88.tsv) · [Rust core](https://github.com/rust-lang/rust/blob/1.88.0/library/core/src/slice/mod.rs) · [Rust alloc](https://github.com/rust-lang/rust/blob/1.88.0/library/alloc/src/slice.rs)

| Classification at the inspected revision | Methods |
| --- | ---: |
| Direct | 18 |
| Limited by input, output or failure behavior | 78 |
| Composable from existing operations | 0 |
| Missing | 0 |
| Safe Rust method returning raw pointers | 4 |
| Unsafe Rust method | 9 |

For example, Rust's `iter_mut` lets callers retain several disjoint mutable references. Vive lends one element per callback, so the TSV classifies the method as limited. The counts describe API correspondence. Each linked comparison records the compiler and inputs used for its own behavioral checks.
