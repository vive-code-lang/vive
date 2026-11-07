# Generic slice methods

The table covers 109 stable inherent methods on generic Rust 1.88 `[T]` in the core and alloc slice modules. It includes the deprecated `connect` alias. Specialized methods for strings or particular primitive element types, trait methods, and the methods of iterator objects are outside this count. Every row links its Rust declaration and records the checked Vive source that was inspected. [Method table](rust-slice-1.88.tsv) · [Rust core slice source](https://github.com/rust-lang/rust/blob/1.88.0/library/core/src/slice/mod.rs) · [Rust alloc slice source](https://github.com/rust-lang/rust/blob/1.88.0/library/alloc/src/slice.rs)

| Coverage | Methods |
| --- | ---: |
| Direct | 18 |
| Limited by input type, output type or failure behavior | 78 |
| Composable from existing operations | 0 |
| Missing | 0 |
| Safe Rust method returning raw pointers | 4 |
| Unsafe Rust method | 9 |

A lexical mutable child can sort stably, sort unstably or select an interior or endpoint rank by the caller’s declared element order. Projected order may exclude a mandatory payload field. The payload moves with its resident. Rank selection leaves the partition in the child and returns through an ordinary exit. [Natural ordering](../slice_natural_order.vive) · [Rust and ownership comparisons](../../bench/slice-bound-sort/README.md)

An equal-length shared slice can replace a vector interval or fill a checked mutable child in separate storage. Both interfaces preserve the completed prefix when the provider stops. The vector cursor transfers each old item for settlement. The mutable-child provider updates the original slot and can reuse its allocation. The compiler rejects source and destination loans from the same child. On this compiler it also rejects copying from one split child into its disjoint sibling. [Vector cursor](../slice_clone.vive) · [Checked provider](../slice_clone_by.vive) · [Rust ownership comparison](../../bench/clone-from-slice/README.md)

Chunk-row views support indexed access without traversing earlier rows. The shared view is anchored to its source slice. The mutable visitor borrows the full-row region and remainder together and may edit the same row more than once. The reverse partition preserves row order after the short prefix. Rust exposes statically sized arrays and panics on zero width. [Implementation](../slice_chunk_rows.vive) · [Rust comparisons](../../bench/slice-chunks/rows/README.md)

The first and last mutable chunk operations borrow a width-checked part of an existing mutable child. Their split variants lend both parts at once, in source order. Zero width visits an empty chunk. An oversized width refuses before calling the visitor. Rust encodes the width in its array type. [Implementation](../slice_chunks_mut.vive) · [Owning comparisons and costs](../../bench/slice-chunks/mutable/README.md#first-and-last-chunks)

Two mutable range requests can now lend both selected regions of one buffer or existing child to a single checked callback. The callback receives the two ranges in the requested order, even when the second comes earlier in memory. A refusal leaves earlier visitor edits in place. The first library overloads accept exactly two ranges or indices. [Implementation](../slice_disjoint_mut.vive) · [Rust ownership histories and costs](../../bench/slice-disjoint/README.md)

A mutable child can lend its first, last or indexed resident to a checked visitor. Forward and reverse walks restore the current resident before stopping on a refusal. These four rows use a scoped visitor; Rust returns exclusive references or an iterator. [Mutable resident visits](../../bench/slice-edit/README.md)

An immutable slice of owned vectors can produce a concatenated vector, or a vector with a borrowed separator inserted between adjacent rows. Empty rows still have boundaries. Generic callers supply one clone for each borrowed item and can recover their completed prefix on interruption. A word provider supplies those copies directly. Arbitrary `Borrow` receivers and string joins remain outside this entry. [Provider](../slice_join.vive) · [Rust and custody comparison](../../bench/slice-join/README.md)

For example, `slice_strip_prefix` returns a shared range anchored to its haystack. A Vive vector can reverse an interval in place, while Rust `reverse` also accepts an arbitrary mutable subslice. The table records that as limited. Generic mutable element and disjoint-range loans and several borrowed iterator adapters account for many missing entries. [Ownership and tests](../../bench/slice-match/README.md)

Shared windows, chunks and reverse chunks iterate from either end without copying elements. The exact chunk iterators return the original short remainder. A zero width takes Vive’s ordinary refusal exit. Rust panics on that input, so all five constructors count as limited. [Checked windows](../../bench/slice-windows/README.md) · [Checked chunks](../../bench/slice-chunks/README.md)

Mutable chunks own the original buffer until close. Forward, reverse and exact cursors have an exact remaining length and can visit from either end. The visitor borrows one chunk for the duration of the call. Taking the exact remainder consumes the cursor and returns the buffer, including any edits the visitor made before refusing. Rust lets a caller retain several yielded mutable borrows. Fixed-array chunk views remain separate. [Mutable chunks and Rust comparison](../../bench/slice-chunks/mutable/README.md)

A standalone shared slice can now create a double-ended iterator. Its elements and unread suffix borrow the original descriptor, so a caller can keep an element reference after dropping the cursor. [Iterator implementation](../slice_iter.vive) · [Ownership and Rust checks](../../bench/slice-iter/README.md)

The four shared predicate splitters return borrowed chunks of the original slice. Unbounded cursors can advance from either end. Bounded cursors yield the final remainder without invoking the predicate. The caller evaluates the predicate on each borrowed probe and passes its answer back, so these four methods count as limited. [Predicate splitting](../../bench/slice-split/README.md)

Mutable predicate splitters own both their input and their predicate. Each visit lends an original bounded piece and returns the visitor on either exit. The unbounded and inclusive cursors accept alternating ends, while bounded cursors skip the predicate on their last piece. A predicate refusal keeps the unread interval and any state already updated by the predicate. [Five mutable split methods and Rust comparisons](../../bench/slice-split/mutable/README.md)

Inclusive splitting keeps a separator at the end of its chunk. Forward traversal tests the final element. Reverse traversal begins its search one element earlier because the last element already belongs to the chunk being returned. Empty input yields no chunk. The Rust and Vive receivers compare predicate calls, chunk bounds and addresses in the original backing. [Checked implementation](../slice_split_inclusive.vive) · [Rust receiver](../../bench/slice-split-inclusive/stock.rs)

An owning mutable slice cursor can take a one-sided range or either endpoint and keep the complementary interval. An invalid request leaves the remainder available. A valid empty range is still visited. On close, the cursor returns the whole buffer and the bounds of the remaining slice. [One-sided range implementation](../slice_take_mut.vive) · [Rust and cost comparisons](../../bench/slice-split/mutable/README.md#one-sided-mutable-ranges)

Mutable adjacent grouping passes each pair to the predicate in its original left-to-right order, including when advancing from the back. Its owning cursor can mix directions and lends one mutable group at a time. An already-borrowed child can visit its groups in either direction, leaving the rest of the parent untouched. A predicate refusal retains the unread range. A visitor refusal keeps its edits and consumes the group. [Checked grouping](../slice_chunk_by_mut.vive) · [Rust and cost comparisons](../../bench/slice-chunk-by/README.md#mutable-groups)

Adjacent grouping asks the caller about two neighboring elements in their original order, even during reverse traversal. The caller may retain a completed group or an earlier element reference while asking for the next group. An empty slice is sorted. For a nonempty slice, `is_sorted_by` needs only the first forward group and succeeds when that group covers the whole input. The receiver compares each predicate call and result with Rust for stateful and stateless predicates. [Checked implementation](../slice_chunk_by.vive) · [Rust receiver](../../bench/slice-chunk-by/stock.rs) · [Held-reference client](../../bench/slice-chunk-by/held.vive.in)

A caller can supply the ordering or partition predicate for each borrowed resident. A projected-key search uses the same probe and computes its key in the caller. The search table cites `56a166fc` for these three rows. Its checks compare each comparison ordinal and the final position with Rust 1.88. [Checked search](../slice_search_by.vive) · [Rust comparison cases](../../bench/slice-search-by/check.py)

An owning boxed slice can transfer its backing allocation to a vector. The resulting capacity equals the slice length. [Boxed-slice conversions](../../bench/boxed-slice/README.md)

A synchronous `split.call` lends the two checked halves of one initialized vector and restores the owner after the callback. Within a child, `slice.swap` checks child-relative positions and `slice_reverse_mut<T>` reverses its original residents. Both halves stay tied to the call. [Exclusive child implementation](../mutable_slice.vive) · [Owning-element receiver](../../bench/typed-slice-loans/lexical/check_swap.py)

A nominal comparator compares borrowed neighbors using the opaque three-valued `Ordering`. The same method sorts a mutable child in place. A temporary shared view of that child must end before the next write, and a refused comparison keeps every original element in the vector. The method table counts both operations as limited because Rust accepts mutable closures. [Scoped sorting and Rust comparison](../../bench/slice-bound-sort/README.md) · [Shared sortedness](../slice_order_by.vive)

Rank selection places the pivot at its requested child-relative index. The checked operation preserves both the full set of residents and the untouched sibling. Rust returns three mutable borrows, while the Vive caller continues with its lexical child and can borrow a shared view before its next write. [Rank implementation](../slice_unstable_by.vive) · [Owning selection and comparator refusals](../../bench/slice-bound-sort/check_select_owners.py)

A stable sort of the child also accepts a nominal comparator. It recognizes ascending and strictly descending runs, merges original indices, then applies the permutation after comparison finishes. If either scratch allocation fails, it merges the original residents in place. Equal keys retain encounter order on ordinary comparator refusal as well as success. [Stable implementation](../slice_stable_by.vive) · [Rust and ownership comparisons](../../bench/slice-bound-sort/README.md#stable-comparator-sorting)

A mutable child can be split again at a relative cut. `slice_split_first_mut` and `slice_split_last_mut` pass the selected endpoint first and the remainder second. A visitor can edit both ranges before returning or refusing. The endpoint receiver exchanges both original residents with supplied owning values. A child can also rotate left or right in place. [Checked endpoint exchanges](../../bench/typed-slice-loans/lexical/end_exchanges.vive) · [Rotation and measurements](../../bench/typed-slice-loans/lexical/README.md#nested-splits-and-rotation)

A cached projection runs at most once per resident. A separate entry accepts keys that must be explicitly settled. It settles every acquired key on success or refusal, including after a settlement declines. The original child stays in encounter order until projection, scratch allocation and settlement finish. [Cached-key implementation](../slice_stable_by.vive) · [Rust, ownership and allocation comparison](../../bench/slice-bound-sort/check_cached_owners.py)
