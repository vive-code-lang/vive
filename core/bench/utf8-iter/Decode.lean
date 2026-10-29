import Std.Tactic.BVDecide

namespace Vive.Std.Utf8Chars

private def payload (x : BitVec 64) := x &&& (63 : BitVec 64)
private def forward (acc x : BitVec 64) := (acc <<< 6) ||| payload x
private def atShift (x : BitVec 64) (n : Nat) := x <<< n

/-- Assembly in the opposite traversal orders agrees on the full 64-bit word.
    The three statements use the respective UTF-8 lead and continuation masks. -/
theorem two_orders (a b : BitVec 64) :
    forward (a &&& 31) b = (payload b ||| atShift (a &&& 31) 6) := by
  unfold forward payload atShift
  bv_decide

theorem three_orders (a b c : BitVec 64) :
    forward (forward (a &&& 15) b) c =
    (payload c ||| atShift (payload b) 6 ||| atShift (a &&& 15) 12) := by
  unfold forward payload atShift
  bv_decide

theorem four_orders (a b c d : BitVec 64) :
    forward (forward (forward (a &&& 7) b) c) d =
    (payload d ||| atShift (payload c) 6 ||| atShift (payload b) 12 ||| atShift (a &&& 7) 18) := by
  unfold forward payload atShift
  bv_decide

#print axioms two_orders
#print axioms three_orders
#print axioms four_orders
end Vive.Std.Utf8Chars
