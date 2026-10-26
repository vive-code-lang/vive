import Reference

namespace Vive.IEEE

/-- A width-preserving bit round trip also holds for signaling NaN payloads. -/
theorem bit_roundtrip (p : Precision) (x : Raw p) :
    BitVec.ofNat p.width x.toNat = x := by simp

theorem midpoint_even (q : Nat) (even : q%2 = 0) :
    nearestEven (2*q+1) 2 0 = q := by
  have quotient : (2*q+1)/2 = q := by omega
  have remainder : (2*q+1)%2 = 1 := by omega
  simp [nearestEven, quotient, remainder, even]

theorem midpoint_odd (q : Nat) (odd : q%2 = 1) :
    nearestEven (2*q+1) 2 0 = q+1 := by
  have quotient : (2*q+1)/2 = q := by omega
  have remainder : (2*q+1)%2 = 1 := by omega
  simp [nearestEven, quotient, remainder, odd]

end Vive.IEEE
