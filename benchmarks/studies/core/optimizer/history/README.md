# Archived optimizer measurements

Three development studies were kept in the project's review ref. This snapshot preserves their original reports and measurements so a normal checkout can reproduce the microbenchmarks and inspect the historical numbers.

| Directory | Original revision | Original path |
| --- | --- | --- |
| `byte-order` | `49acd835ea51f475144b4378b32bec1932a3ba05` | `core/bench/optimizer/byte-order/` |
| `layout-maps` | `bbf23d4ea7aa9c70174f51e725d8e82aa3c47120` | `core/bench/optimizer/layout-maps/` |
| `source-flow` | `13aa7d7f97f1cfc6d5deb2477678eaf0e0a0e7d5` | `core/bench/optimizer/source-flow/` |

The files under these three directories are byte-for-byte copies. Commands and links inside the original reports refer to the original checkouts. Use the [current compiler diagnostics](../README.md) or the [native cases](../../../../cases/core/optimizer/opt_support/README.md) for fresh measurements.

The scalar DefraDB comparator in [opt_order](../../../../cases/core/optimizer/opt_order/order.vive) comes from `49acd835e:ports/defradb/unique_index/compare.vive`. Its procedure body and the two original controls are preserved. The runner selects the input prelude for the compiler being tested. A development fixture at `9f7891289:core/bench/optimizer/byte-order/scalar.vive` used the same scalar comparison under the name `scalar`. The word-at-a-time benchmark uses today's [standard library comparator](../../../../../core/std/byte_order.vive) and the same native controls and keys.

[opt_xor](../../../../cases/core/optimizer/opt_xor/xor.vive) instantiates the captured XOR worker and `u24be` to `u24le` map from `90b5795e4:core/bench/optimizer/layout-maps/xor_check.py`. The original generator covered all field widths and both disjoint and in-place views. This case checks disjoint packed 24-bit values, overflow refusal and the empty view.

[multiview.vive](multiview.vive) preserves the independent multi-view scan fixture from `1e800d269cc2131a08b52dc17f095661b251eb73:core/bench/optimizer/byte-loops/multiview.vive` in the current source syntax.
