-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Rows
import ViveProofs.Renderer.Views.Copy.Rows

/-! Evaluate the scalar shift and mask selected for each byte lane
    under the emitted C integer promotions. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open Counted (constant operand)
open Workers (WordVal)
variable {get : C.Scalar.Lookup} {k : Nat}

theorem literal (v : UInt64) : WordVal get (constant v) v := eval_literal (word_range v)

def move (x : UInt64) (k : Nat) (left : Bool) :=
  if left then x <<< k.toUInt64 else x >>> k.toUInt64

theorem smallShift (ok : k < 64) : k.toUInt64 % 64 = k.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_mod]
  change k % 2^64 % 64 = k % 2^64
  omega

theorem shifted_word (arg : WordVal get (operand v) x) (ok : k < 64) (left : Bool) :
    WordVal get (shift v k left) (move x k left) := by
  have amount := Words.eval_masked (literal (get:=get) k.toUInt64)
  have same := smallShift ok
  by_cases zero : k=0
  · subst k; cases left <;> simpa [shift,move] using arg
  · cases left
    · have done := (eval_binary .shr arg amount).trans (Words.shr x k.toUInt64)
      rw [same] at done
      simpa only [shift,move,zero,if_false,Bool.false_eq_true] using done
    · have done := (eval_binary .shl arg amount).trans (Words.shl x k.toUInt64)
      rw [same] at done
      simpa only [shift,move,zero,if_false,if_true] using done

theorem low (v : UInt64) : v &&& 255 = v.toUInt8.toUInt64 := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and,show (255 : UInt64).toNat = 2^8-1 by rfl,Nat.and_two_pow_sub_one_eq_mod]
  simp

theorem wordValue (h : Eval get e ty x.toNat) : C.Views.value get e = some (x : UInt64) := by
  rw [C.Views.value,h]
  simp [C.Views.toWord,Workers.word_cast]

theorem octet (v : WordVal get (operand e) x) :
    C.Views.value get (Copy.octet e) = some x.toUInt8.toUInt64 := by
  have h : Eval get (Copy.octet e) .u32 x.toUInt8.toUInt64.toNat := by
    have result := Words.LowBits.mask v (literal 255) (.inr (by decide))
    rw [low x] at result
    exact result
  exact wordValue h

end ViveProofs.Renderer.Views.Mapping
