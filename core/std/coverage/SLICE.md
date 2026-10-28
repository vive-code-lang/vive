# Generic slice methods

The table covers 109 stable inherent methods on generic Rust 1.88 `[T]` in the core and alloc slice modules. It includes the deprecated `connect` alias. Specialized methods for strings or particular primitive element types, trait methods, and the methods of iterator objects are outside this count. Every row links its Rust declaration and records the checked Vive source that was inspected. [Method table](rust-slice-1.88.tsv) · [Rust core slice source](https://github.com/rust-lang/rust/blob/1.88.0/library/core/src/slice/mod.rs) · [Rust alloc slice source](https://github.com/rust-lang/rust/blob/1.88.0/library/alloc/src/slice.rs)

| Coverage at `ad356dae` | Methods |
| --- | ---: |
| Direct | 11 |
| Limited by input type, output type or failure behavior | 29 |
| Composable from existing operations | 3 |
| Missing | 53 |
| Safe Rust method returning raw pointers | 4 |
| Unsafe Rust method | 9 |

For example, `slice_strip_prefix` returns a shared range anchored to its haystack. A Vive vector can reverse an interval in place, while Rust `reverse` also accepts an arbitrary mutable subslice. The table records that as limited. Generic mutable element and disjoint-range loans, per-call comparators and several borrowed iterator adapters account for many missing entries. [Ownership and tests](../../bench/slice-match/README.md)

Shared windows, chunks and reverse chunks iterate from either end without copying elements. The exact chunk iterators return the original short remainder. A zero width takes Vive’s ordinary refusal exit. Rust panics on that input, so all five constructors count as limited. [Checked windows](../../bench/slice-windows/README.md) · [Checked chunks](../../bench/slice-chunks/README.md)
