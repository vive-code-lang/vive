-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Rotate.Part.Frame

namespace Vive.Core.Reference.Library.WordDeque.Rotate.Part
open Adapter
variable {α : Type} [Resident α]

private def stable (t : Phase) := ∀ (x : Input α t) saved,
  (scheme (α:=α)).invariant.progress ⟨t,x⟩ 0 ((target t).destination true (env t x) saved)

private theorem begin_ : stable (α:=α) .start := by
  intro x slots
  let s := x.val
  let after := {s with saved:=slots}
  refine ⟨⟨_,node after⟩,rfl,rfl,?_,?_⟩
  · rw [present]
    change frame s _ _ _ slots = (loop false _ _).eval ((values s).withSaved slots)
    rw [render]
    change frame s _ s.deq.head.toUInt64 s.rest.toUInt64 slots =
      frame s _ s.initial (Function.min.eval s.a s.b) slots
    have eq : s.initial=s.deq.head.toUInt64 ∧ s.rest=min s.a.toNat s.b.toNat := x.property
    have n := Term.minimum s.a.toNat_lt s.b.toNat_lt
    simp only [UInt64.ofNat_toNat] at n
    rw [eq.1,eq.2,n];rfl
  · change 1+budget _ (node after) ≤ 2+pieces s.dir s.deq s.rest
    rw [remaining]
    change 1+(1+pieces s.dir s.deq s.rest) ≤ _
    omega

private theorem stop : stable (α:=α) .stop := by
  intro x _
  refine ⟨?_,by change 1 ≤ 1+pieces ..;omega⟩
  change result x.val = _
  have e : x.val.result=x.val.deq := by unfold Run.result;rw [show x.val.rest=0 from x.property,zero _ x.val.valid]
  unfold result;rw [e];rfl

private theorem updated (x : Input α (.move d)) (slots : Slots) :
    let s := x.val
    frame (s.next slots) s.moved.image.storage s.moved.head.toUInt64 (s.rest-s.chunk).toUInt64 slots =
      (loop true (Term.next d) (Formula.var .rest-Term.size d)).eval ((values s).withSaved slots) := by
  let s := x.val
  dsimp only
  have dist : Term.eval s (Formula.var .rest-Term.size d) = (s.rest-s.chunk).toUInt64 := by
    rw [Term.sub,Term.amount x]
    exact word_sub (width_le ..).1
  rw [render,(Term.reaches x).2.2.2,dist]
  unfold frame;rw [same_args];rfl

private theorem tick (d : Operation) : stable (α:=α) (.move d) := by
  intro x slots
  let s := x.val
  let after := s.next slots
  refine ⟨⟨_,node after⟩,rfl,?_,?_,?_⟩
  · change result (s.next slots) = result s
    unfold result;rw [Run.remains,same_args];rfl
  · exact (present after).trans (updated x slots)
  · change 1+budget _ (node after) ≤ 1+pieces s.dir s.deq s.rest
    rw [remaining]
    have fewer : pieces after.dir after.deq after.rest < pieces s.dir s.deq s.rest :=
      smaller s.dir s.valid x.property.1 s.fits s.spare
    omega

theorem sound : (scheme (α:=α)).soundFor true
  | .start => begin_
  | .stop => stop
  | .move d => tick d

end Vive.Core.Reference.Library.WordDeque.Rotate.Part
