-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
/-! Value bounds for fixed-width integers, including the wider C targets. -/
namespace Vive.Core.IntegerBounds

@[simp] abbrev pow2 (width : Nat) : Int := 2 ^ width

@[inline] private def bit (width : Nat) : Int := Int.ofNat (1 <<< width)

@[csimp] private theorem pow2_eq_bit : pow2 = bit := by
  funext width
  simp [pow2,bit,Nat.shiftLeft_eq,Int.natCast_pow]

@[simp] abbrev lower (signed : Bool) (width : Nat) : Int := if signed then -(pow2 (width - 1)) else 0
@[simp] abbrev upper (signed : Bool) (width : Nat) : Int := pow2 (if signed then width - 1 else width) - 1

end Vive.Core.IntegerBounds
