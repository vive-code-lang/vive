-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Exports.Conversion
import ViveProofs.Arithmetic.Order.Result
import ViveProofs.Arithmetic.Order.Policy

/-!
# Public C result of the IEEE order library

`ieee_order` binds the ten selected comparisons and extrema
to their mathematical results in the complete caller store.
The operands are word carriers of raw binary32 or binary64
encodings, so the computation uses integer operations throughout.
The comparison keys from selected private workers are part of
the verified result expression.
-/

namespace ViveProofs.Exports.Conversion

open Arithmetic.Order (comparison comparison_law output)

/-- For either precision and all operand patterns, the exported
    function terminates successfully and writes exactly the
    numerical predicate or selected IEEE number to the destination. -/
theorem ieee_order (c : CertifiedFile files name req (comparison p op)) (x y : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incomingPair x y) dst caller fuel = .returned ok out) ↔
      ok = true ∧ out = publication caller dst (output p op x y) :=
  pair_iff c (comparison_law p op) x y ready

/-- The sort key preserves every bit of distinction in the source precision. -/
theorem ieee_sort_key (c : CertifiedFile files name req (Arithmetic.Order.sortKey p)) (x : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incoming x) dst caller fuel = .returned ok out) ↔
      ok = true ∧ out = publication caller dst (Arithmetic.Order.rank p x) :=
  returned_iff c (Arithmetic.Order.rank_law p) x ready

/-- Recover the IEEE encoding from the low bits of any rank word. -/
theorem ieee_from_sort_key (c : CertifiedFile files name req (Arithmetic.Order.fromSortKey p)) (x : UInt64)
    (ready : Writable .u64 dst caller) :
    (∃ fuel, c.code.run (incoming x) dst caller fuel = .returned ok out) ↔
      ok = true ∧ out = publication caller dst (Arithmetic.Order.unrank p x) :=
  returned_iff c (Arithmetic.Order.unrank_law p) x ready

end ViveProofs.Exports.Conversion
