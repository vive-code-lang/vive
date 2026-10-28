# Generic slice methods

The table covers 109 stable inherent methods on generic Rust 1.88 `[T]` in the core and alloc slice modules. It includes the deprecated `connect` alias. Specialized methods for strings or particular primitive element types, trait methods, and the methods of iterator objects are outside this count. Every row links its Rust declaration and records the checked Vive source that was inspected. [Method table](rust-slice-1.88.tsv) · [Rust core slice source](https://github.com/rust-lang/rust/blob/1.88.0/library/core/src/slice/mod.rs) · [Rust alloc slice source](https://github.com/rust-lang/rust/blob/1.88.0/library/alloc/src/slice.rs)

| Coverage | Methods |
| --- | ---: |
| Direct | 15 |
| Limited by input type, output type or failure behavior | 30 |
| Composable from existing operations | 4 |
| Missing | 47 |
| Safe Rust method returning raw pointers | 4 |
| Unsafe Rust method | 9 |

For example, `slice_strip_prefix` returns a shared range anchored to its haystack. A Vive vector can reverse an interval in place, while Rust `reverse` also accepts an arbitrary mutable subslice. The table records that as limited. Generic mutable element and disjoint-range loans and several borrowed iterator adapters account for many missing entries. [Ownership and tests](../../bench/slice-match/README.md)

Shared windows, chunks and reverse chunks iterate from either end without copying elements. The exact chunk iterators return the original short remainder. A zero width takes Vive’s ordinary refusal exit. Rust panics on that input, so all five constructors count as limited. [Checked windows](../../bench/slice-windows/README.md) · [Checked chunks](../../bench/slice-chunks/README.md)

A standalone shared slice can now create a double-ended iterator. Its elements and unread suffix borrow the original descriptor, so a caller can keep an element reference after dropping the cursor. [Iterator implementation](../slice_iter.vive) · [Ownership and Rust checks](../../bench/slice-iter/README.md)

The four shared predicate splitters return borrowed chunks of the original slice. Unbounded cursors can advance from either end. Bounded cursors yield the final remainder without invoking the predicate. The caller evaluates the predicate on each borrowed probe and passes its answer back, so these four methods count as limited. [Predicate splitting](../../bench/slice-split/README.md)

A caller can supply the ordering or partition predicate for each borrowed resident. A projected-key search uses the same probe and computes its key in the caller. The search table cites `56a166fc` for these three rows. Its checks compare each comparison ordinal and the final position with Rust 1.88. [Checked search](../slice_search_by.vive) · [Rust comparison cases](../../bench/slice-search-by/check.py)

An owning boxed slice can transfer its backing allocation to a vector. The resulting capacity equals the slice length. [Boxed-slice conversions](../../bench/boxed-slice/README.md)
