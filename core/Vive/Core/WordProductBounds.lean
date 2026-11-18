import Vive.Core.IR.Program

namespace Vive.Core.WordProducts

/-- The two word operations recover the complete unsigned mathematical product. -/
theorem reconstruct (a b : UInt64) :
    ((.mulHi : Bin).eval a b).toNat * 2^64 + ((.mul : Bin).eval a b).toNat = a.toNat * b.toNat := by
  have fits : a.toNat * b.toNat / 2^64 < 2^64 :=
    (Nat.div_lt_iff_lt_mul (by decide)).2
      (Nat.mul_lt_mul_of_lt_of_le (UInt64.toNat_lt a) (Nat.le_of_lt (UInt64.toNat_lt b)) (by decide))
  change (UInt64.ofNat (a.toNat * b.toNat / 2^64)).toNat * 2^64 + (a*b).toNat = _
  rw [UInt64.toNat_ofNat_of_lt' fits, UInt64.toNat_mul, Nat.mul_comm (a.toNat * b.toNat / 2^64) (2^64)]
  exact Nat.div_add_mod _ _

end Vive.Core.WordProducts
