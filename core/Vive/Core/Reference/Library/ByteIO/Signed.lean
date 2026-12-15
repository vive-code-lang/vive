-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteIO.Model
import Vive.Core.IR.Word.ShiftProof

/-! The sign-extended halfword represents the mathematical i16
    value in a full i64. The writer accepts exactly that range. -/
namespace Vive.Core.Reference.Library.ByteIO

namespace Signed
def number (bits : IR.WordWidth) (x : UInt64) := (IntRep.mk true bits).decode x
def valid (x : UInt64) := -32768 ≤ number .u64 x ∧ number .u64 x ≤ 32767
private theorem representation (x : UInt64) :
    (extend x).toNat = if x.toNat % 65536 < 32768 then x.toNat % 65536 else (2^64-65536)+x.toNat % 65536 := by
  rw [extend,←UInt64.toNat_toBitVec,IR.WordWidth.signedShift_bits,BitVec.toNat_ofInt,
    BitVec.toInt_eq_toNat_cond,BitVec.toNat_setWidth,UInt64.toNat_toBitVec]
  simp [IR.WordWidth.bits]
  split <;> split <;> omega
private theorem half (x : UInt64) : number .u16 x = ((x.toNat:Int) + 32768) % 65536 - 32768 := by
  change ((x.toNat:Int) - -32768) % 65536 + -32768 = _
  omega
private theorem full (x : UInt64) : number .u64 x = ((x.toNat:Int) + 2^63) % (2^64) - 2^63 := by
  change ((x.toNat:Int) - -(2^63)) % (2^64) + -(2^63) = _
  omega
theorem sign (x : UInt64) : number .u64 (extend x) = number .u16 x := by
  rw [full,half,representation]
  split <;> omega
theorem accepts (x : UInt64) : extend x = x ↔ valid x := by
  have bound := x.toNat_lt
  rw [←UInt64.toNat_inj,representation,valid,full]
  split <;> omega
theorem low (x : UInt64) : (wire .i16 x).toNat = x.toNat % 65536 := by
  change (extend x &&& 65535).toNat=_
  rw [UInt64.toNat_and,show (65535 : UInt64).toNat = 2^16-1 from rfl,Nat.and_two_pow_sub_one_eq_mod,representation]
  split <;> omega
theorem inverse (x : UInt64) : extend (wire .i16 x) = extend x := by
  rw [←UInt64.toNat_inj,representation,representation,low,Nat.mod_mod]
theorem repeated (x : UInt64) : extend (extend x)=extend x := by
  apply (accepts _).mpr
  rw [valid,sign,half]
  omega
theorem restored (x : UInt64) (h : x.toNat < 65536) : wire .i16 (extend x) = x := by
  rw [←UInt64.toNat_inj,low,representation]
  split <;> omega
end Signed

end Vive.Core.Reference.Library.ByteIO
