-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Paint.Bulk
import ViveProofs.Renderer.Ordered.Span
import ViveProofs.Renderer.Views.Group.Order

/-! The terminal test and the parsed runtime span call agree
    whenever the count is positive. The guard checks the value
    before its integer cast, so each admitted byte is exact. -/
namespace ViveProofs.Renderer.Views.Paint
open Vive C.Views C.Views.Paint
open C.Views.Counted (operand constant bump)

open Workers (WordVal)
variable {p : Plan} {vars : Vars} {s : Slots} {lo hi b : UInt64} {d : Descriptor}

theorem helper (code : C.Scalar.Ordered.Span.Checked header) (lo hi len n : UInt64) :
    code.run (C.Scalar.Ordered.Span.contiguous n len lo) = some (Bounds.span.test lo hi n len) :=
  Renderer.Ordered.Span.evaluated code _

def remaining (lo hi : UInt64) := if lo.toNat < hi.toNat then hi-lo else 0

theorem extent_iff (enter : lo.toNat < hi.toNat) (mode : Bounds) :
    mode.test lo hi (remaining lo hi) d.len = true ↔ hi.toNat ≤ d.len.toNat := by
  cases mode
  · simp [Bounds.test,UInt64.le_iff_toNat_le]
  · rw [Bounds.test,Renderer.Ordered.Span.bytes]
    have use_ : (remaining lo hi).toNat = hi.toNat - lo.toNat := by
      rw [remaining,if_pos enter,UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
    simp only [←UInt64.toNat_inj,use_,show (0:UInt64).toNat = 0 by rfl]
    omega

def accept (p : Plan) (lo hi b : UInt64) (d : Descriptor) :=
  p.expected.all (b == ·) ∧ lo.toNat < hi.toNat ∧
  p.minimum ≤ remaining lo hi ∧ remaining lo hi ≤ p.maximum ∧ hi.toNat ≤ d.len.toNat ∧ b.toNat ≤ 255
instance : Decidable (accept p lo hi b d) := by unfold accept; infer_instance

def task (p : Plan) (lo hi b : UInt64) (d : Descriptor) : Job := ⟨p,d,b,lo,remaining lo hi⟩

theorem exactBounds (h : accept p lo hi b d) :
    Room (task p lo hi b d) ∧ (task p lo hi b d).stop = hi := by
  rcases h with ⟨_,enter,_,_,room,_⟩
  have used : (remaining lo hi).toNat = hi.toNat-lo.toNat := by
    rw [remaining,if_pos enter,UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
  have width := hi.toNat_lt
  constructor
  · unfold Room task
    dsimp only
    omega
  · change lo + remaining lo hi = hi
    rw [remaining,if_pos enter,UInt64.add_comm,UInt64.sub_add_cancel]

theorem permission (lo : WordVal (lookup vars s) (operand p.index) x) (hi : WordVal (lookup vars s) p.limit n)
    (view : getView vars s p.view true = some d) (color : WordVal (lookup vars s) p.color b)
    (needed : 0 < p.minimum) :
    p.open? vars s = some (if accept p x n b d then some (task p x n b d) else none) := by
  let get := lookup vars s
  have count : value get p.measure = some (remaining x n) := integer (Group.estimate_value hi lo)
  have want : p.wanted get = some (p.expected.all (b == ·)) := by
    cases e : p.expected
    · simp [Plan.wanted,e]
    · simp [Plan.wanted,e,get,integer color]
  dsimp only [get] at count want
  simp only [Plan.open?,want,count,integer lo,integer hi,view,integer color,Option.bind_eq_bind,Option.some_bind,
    Option.pure_def,Bool.or_eq_true,Bool.not_eq_true',decide_eq_true_eq]
  by_cases enter : x.toNat < n.toNat
  · have enough : p.bounds.test x n (remaining x n) d.len = decide (n.toNat ≤ d.len.toNat) :=
      Bool.eq_iff_iff.mpr (by simpa using extent_iff enter p.bounds)
    simp only [enough,accept,enter,true_and,task,UInt64.lt_iff_toNat_lt,UInt64.le_iff_toNat_le,
      show (255:UInt64).toNat = 255 by rfl]
    cases p.expected.all (b == ·) <;> simp
    split <;> split <;> first | rfl | omega | (split <;> first | rfl | omega | (split <;> first | rfl | omega))
  · simp [accept,remaining,enter,needed]

end ViveProofs.Renderer.Views.Paint
