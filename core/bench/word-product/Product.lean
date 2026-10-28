import Std

namespace Vive.Std.WordProduct

private abbrev radix : Nat := 2^64

theorem reconstruct (a b : UInt64) :
    let p := a.toNat * b.toNat
    p % radix + radix * (p / radix) = p :=
  Nat.mod_add_div _ _

theorem high_fits (a b : UInt64) : a.toNat * b.toNat / radix < radix := by
  apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).2
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt a.toNat_lt_size))
    (Nat.mul_lt_mul_of_pos_left b.toNat_lt_size (by decide : 0 < radix))

#print axioms reconstruct
#print axioms high_fits
end Vive.Std.WordProduct
