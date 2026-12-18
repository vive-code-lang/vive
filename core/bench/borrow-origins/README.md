# Borrowing a result from more than one input

A result `-> item:&K@left|right` may borrow from either input on success. Write `! item:&K@left|right` for a result lent on refusal. Both inputs must arrive as live shared references or slices and remain live on both exits. While the caller holds the result, both actual inputs remain borrowed. If the caller needs to release an unselected input immediately, separate output slots on distinct exits can retain only the selected input.

The checker follows field and slice projections. If a helper forwards a result with several possible origins, every possible path must reach one of the origins named by the caller. A nested field can outlive an intermediate shared reference. When the intermediate ends, Core checks each path to surviving lenders. A result can escape only through its declared inputs. When different branches assign different read loans to a local reference or slice, the control-flow join retains every possible immediate parent. A vacant branch still cannot supply a live value. The generated storage carries a single reference or slice. A scoped position continues to require its one exact view. The owning Rust host profile continues to require a returned loan to belong to its single shared receiver. [Checked nested choices](choose.vive) · [Slice forwarding](slices.vive) · [Three-way control-flow join](joins.vive)

The proof covers each retained immediate parent and the checker's universal origin test. A single-parent chain takes the direct path. When shared paths meet, a bounded fixed point marks positions whose parents are already covered. This rejects an unlisted origin without enumerating all paths. [Loan model](../../Vive/Core/Loans.lean)

`choose_window` calls `slice_sub` on one input and returns `word[]@a|b`. `window_item` lends an element with `return &window[index]`. Closing the intermediate window leaves that element tied to both possible inputs. `joined_slice` chooses the window locally before taking its first element. The tests cover empty, overflowing and out-of-range inputs with two owned buffers.

The ordered client borrows the rank field of the first member of a two-set union, including shared aliases of one set, equal residents in separately allocated trees, and empty inputs. Rust’s `BTreeSet::union().next()` supplies the stock comparison. [Ordered client](ordered.vive) · [Rust control](union.rs)

From `core/`, build `vive`, `nativeC`, `nativeOwn` and `Vive.Core.Declarations`, then run `python3 bench/borrow-origins/check.py --sanitize`. The runner exercises success and refusal forwarding, early release, narrowing a choice to one root, declaration metadata and the owning host boundary.

## Choose a loan fixture

| What the caller needs | Statement to inspect |
| --- | --- |
| Read a field of one resident | [`&row.field` in a local loan](../read-ref/README.md) follows the enclosing place. |
| Return one projection from a known input | [`item:&T@view`](../borrow-results/README.md) names its backing on the relevant exit. |
| Return one item selected between inputs | [`@left\|right`](choose.vive) protects both inputs for the lifetime of the result. |
| Keep a cursor that requires both exact views in order | [`@a&b`](../paired-positions/README.md) records two dependencies. Swapping them is a type error. |
| Return a contiguous range | [`T[]`](../slices/README.md) keeps its underlying elements in place. |

The [Core specification](../../spec/SPEC.md#vc-005) defines the rules for placing borrowed fields in an anchored record or variant.
