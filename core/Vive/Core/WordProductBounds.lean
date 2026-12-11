-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Word

namespace Vive.Core.WordProducts
open IR

/-- Dividing by the same natural number preserves order. -/
theorem div_mono {x y d : Nat} (le : x ≤ y) : x / d ≤ y / d := by
  cases d with
  | zero => simp
  | succ k => exact (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (Nat.le_trans (Nat.div_mul_le_self ..) le)

theorem high_eq (a b : UInt64) : (Bin.mulHi.eval a b).toNat = a.toNat * b.toNat / 2^64 := by
  have lt : a.toNat * b.toNat < 2^64 * 2^64 := Nat.mul_lt_mul_of_lt_of_lt a.toNat_lt b.toNat_lt
  exact UInt64.toNat_ofNat_of_lt' ((Nat.div_lt_iff_lt_mul (by decide)).mpr lt)

/-- The two word operations recover the complete unsigned mathematical product. -/
theorem reconstruct (a b : UInt64) :
    ((.mulHi : Bin).eval a b).toNat * 2^64 + ((.mul : Bin).eval a b).toNat = a.toNat * b.toNat := by
  rw [high_eq, Bin.eval, UInt64.toNat_mul, Nat.mul_comm (_ / _) (2^64)]
  exact Nat.div_add_mod _ _

end Vive.Core.WordProducts
