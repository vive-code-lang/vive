-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Capacity
import ViveProofs.Renderer.Words.Snapshots
import ViveProofs.Renderer.Views.Operands

/-! A successful checked subtraction and quotient establish the
    entire strided prefix with space for the trailing bytes. -/
namespace ViveProofs.Renderer.Views.Preheader
open Vive Vive.C.Views

open C.Views.Counted (constant)
open Workers (WordVal)
variable {v : C.Scalar.Expr} {get : C.Scalar.Lookup} {len n : UInt64}

private theorem word (k : UInt64) : WordVal get (constant k) k := eval_literal (word_range k)

theorem capacity (t : Capacity.Test) (pos : t.stride ≠ 0) (arg : WordVal get v n)
    (extent : WordVal get (C.Views.Tiling.extent t.view) len) :
    ∃ b, Renderer.Test get (t.exprFor v) b ∧ (b = true → n.toNat*t.stride.toNat + t.start ≤ len.toNat) := by
  have divides {expr size} (ok : WordVal get expr size) :=
    (eval_binary .div ok (word t.stride)).trans (Words.Division.quotient pos)
  have cut {size : UInt64} (ok : n ≤ size / t.stride) : n.toNat*t.stride.toNat ≤ size.toNat := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_div] at ok
    exact Nat.le_trans (Nat.mul_le_mul_right t.stride.toNat ok) (Nat.div_mul_le_self ..)
  unfold Capacity.Test.exprFor Capacity.Test.start
  cases selected : t.offset with
  | none => exact ⟨_,(asWord arg).le (asWord (divides extent)),fun h => cut (of_decide_eq_true h)⟩
  | some k =>
    have safe := (eval_binary .ge extent (word k)).trans (Words.ge len k)
    have room := (eval_binary .sub extent (word k)).trans (Words.sub len k)
    refine ⟨_,eval_and safe ((asWord arg).le (asWord (divides room))),?_⟩
    intro yes
    obtain ⟨first,cmp⟩ := Bool.and_eq_true_iff.mp yes
    have h := cut (of_decide_eq_true cmp)
    have le := of_decide_eq_true first
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)] at h
    change n.toNat*t.stride.toNat+k.toNat ≤ len.toNat
    omega

end ViveProofs.Renderer.Views.Preheader
