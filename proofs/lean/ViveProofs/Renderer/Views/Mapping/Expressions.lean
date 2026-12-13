-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Rows
import ViveProofs.Renderer.Views.Copy.Passage
import ViveProofs.Renderer.Views.Counted.State
import ViveProofs.Renderer.Words.LowBits

/-! Evaluate the scalar shift and mask selected for each byte lane
    under the emitted C integer promotions. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open Counted (constant operand)
open Workers (WordVal)
variable {get : C.Scalar.Lookup} {k : Nat}

theorem literal (v : UInt64) : WordVal get (constant v) v := eval_literal (word_range v)

theorem smallShift (ok : k < 64) : k.toUInt64 % 64 = k.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod]
  change k % 2^64 % 64 = k % 2^64
  omega

theorem low (v : UInt64) : v &&& 255 = v.toUInt8.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,show (255 : UInt64).toNat = 2^8-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem wordValue (h : Eval get e ty x.toNat) : C.Views.value get e = some (x : UInt64) := by
  rw [C.Views.value,h]
  simp [C.Views.toWord,Workers.word_cast]

theorem octet (v : WordVal get (operand e) x) :
    C.Views.value get (maskedByte e) = some x.toUInt8.toUInt64 := by
  have h : Eval get (maskedByte e) .u32 x.toUInt8.toUInt64.toNat := by
    have result := Words.LowBits.mask v (literal 255) (.inr (by decide))
    rw [low x] at result
    exact result
  exact wordValue h

end ViveProofs.Renderer.Views.Mapping
