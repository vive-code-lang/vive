import Std.Tactic.BVDecide

namespace Vive.Std.Utf8Chars

/-- Each decoder emits the same scalar from the same validated UTF-8 bytes.
    The forward loop appends six-bit payloads; the reverse loop places each
    payload at its distance from the end. -/
theorem two_orders (a b : UInt64) :
    ((a &&& 31) <<< 6 ||| (b &&& 63)) = ((b &&& 63) ||| (a &&& 31) <<< 6) := by
  bv_decide

theorem three_orders (a b c : UInt64) :
    (((a &&& 15) <<< 6 ||| (b &&& 63)) <<< 6 ||| (c &&& 63)) =
    ((c &&& 63) ||| (b &&& 63) <<< 6 ||| (a &&& 15) <<< 12) := by
  bv_decide

theorem four_orders (a b c d : UInt64) :
    ((((a &&& 7) <<< 6 ||| (b &&& 63)) <<< 6 ||| (c &&& 63)) <<< 6 ||| (d &&& 63)) =
    ((d &&& 63) ||| (c &&& 63) <<< 6 ||| (b &&& 63) <<< 12 ||| (a &&& 7) <<< 18) := by
  bv_decide

#print axioms two_orders
#print axioms three_orders
#print axioms four_orders
end Vive.Std.Utf8Chars
