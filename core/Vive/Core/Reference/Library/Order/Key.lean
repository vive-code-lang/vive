-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Cases

/-! Toggling the high bit orders all two’s-complement 64-bit
    values by their integer interpretation. The offset is
    constant, so comparisons are unchanged in biased coordinates. -/
namespace Vive.Core.Reference.Library.Order

def sign : UInt64 := 9223372036854775808
def key (signed : Bool) (x : UInt64) := if signed then x ^^^ sign else x
def decode (signed : Bool) (x : UInt64) := if signed then x.toInt64.toInt else (x.toNat : Int)
def shift (signed : Bool) : Int := if signed then 2^63 else 0

private theorem bias (x : BitVec 64) : ((x ^^^ sign.toBitVec).toNat : Int) = x.toInt+2^63 := by
  have e : sign.toBitVec = BitVec.cons true (0#63) := by decide
  rw [e,←BitVec.cons_msb_setWidth (w := 63) x,BitVec.cons_xor_cons]
  simp only [BitVec.xor_zero,BitVec.toInt_eq_msb_cond,BitVec.msb_cons,BitVec.toNat_cons']
  cases x.msb <;> simp [Nat.shiftLeft_eq] <;> omega

theorem interpret (s : Bool) (x : UInt64) : ((key s x).toNat : Int) = decode s x+shift s := by
  cases s
  · simp [key,decode,shift]
  · exact bias x.toBitVec

theorem inject (s : Bool) (x y : UInt64) : x = y ↔ decode s x = decode s y := by
  constructor
  · rintro rfl; rfl
  · intro e
    have a := interpret s x
    have b := interpret s y
    have eq : key s x = key s y := UInt64.toNat_inj.mp (by omega)
    cases s
    · exact eq
    · have e := congrArg (fun w => w ^^^ sign) eq
      simpa [key,UInt64.xor_assoc] using e

theorem lower (s : Bool) (x y : UInt64) : key s x < key s y ↔ decode s x < decode s y := by
  have a := interpret s x
  have b := interpret s y
  rw [UInt64.lt_iff_toNat_lt]; omega

theorem atMost (s : Bool) (x y : UInt64) : key s x ≤ key s y ↔ decode s x ≤ decode s y := by
  have a := interpret s x
  have b := interpret s y
  rw [UInt64.le_iff_toNat_le]; omega

end Vive.Core.Reference.Library.Order
