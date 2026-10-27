# Borrowing a result from more than one input

A result such as `item?:ref<K>@left|right` may borrow from either input. Both inputs must arrive as live shared references or slices and remain live on both exits. While the caller holds the result, both actual inputs remain borrowed. If the caller needs to release an unselected input immediately, separate output slots on distinct exits can retain only the selected input.

The checker follows field and slice projections. If a helper forwards a result with several possible origins, every possible path must reach one of the origins named by the caller. A nested field can outlive the intermediate reference once the result is tied to the declared inputs. When different branches assign different read loans to a local reference or slice, the control-flow join retains every possible immediate parent. A vacant branch still cannot supply a live value. The generated storage carries a single reference or slice. A scoped position continues to require its one exact view. The owning Rust host profile continues to require a returned loan to belong to its single shared receiver. [Checked nested choices](choose.vive) · [Slice forwarding](slices.vive) · [Three-way control-flow join](joins.vive)

The proof covers each retained immediate parent and the checker's universal origin test. A single-parent chain takes the direct path. When shared paths meet, a bounded fixed point marks positions whose parents are already covered. This rejects an unlisted origin without enumerating all paths. [Loan model](../../Vive/Values/Loans.lean)

Separate owned buffers exercise both a returned subrange and a local slice chosen at a join, including empty, overflowing and out-of-range inputs.

The ordered client borrows the rank field of the first member of a two-set union, including shared aliases of one set, equal residents in separately allocated trees, and empty inputs. Rust’s `BTreeSet::union().next()` supplies the stock comparison. [Ordered client](ordered.vive) · [Rust control](union.rs)

From `core/`, build `vive`, `nativeC`, `nativeOwn` and `Vive.Values.Declarations`, then run `python3 bench/borrow-origins/check.py --sanitize`. The runner exercises success and refusal forwarding, early release, narrowing a choice to one root, declaration metadata and the owning host boundary.
