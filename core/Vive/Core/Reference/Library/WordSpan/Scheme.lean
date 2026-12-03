-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordSpan.Slots

/-! Each backedge consumes exactly one logical word. The chosen
    result at the header agrees with the original full-sequence
    result on every continuation, early match or overflow. -/
namespace Vive.Core.Reference.Library.WordSpan

open Adapter
private def validAt (q : Operation) (k : Phase) := ∀ x : Input q k, ∀ slots,
  (scheme q).invariant.progress ⟨_,x⟩ 0 ((target q k).destination true (env q k x) slots)
private theorem start : validAt q .start := by
  intro x slots
  let c := Cursor.begin q x slots
  refine ⟨⟨_,node c⟩,rfl,rfl,?_,?_⟩
  · rw [present]
    change _ = (Flow.Site.mk q.pc (mid (lit 0) (lit 0) q) 0).eval ((env q .start x).withSaved slots)
    cases q <;> simp only [Flow.Site.eval,mid,Env.slots,List.map_toArray,List.map_cons,List.map_nil] <;> rfl
  · change 1+(x.xs.size+1) ≤ x.xs.size+2; omega

private theorem end_ : validAt q (.loop .done) := by
  intro x _
  refine ⟨?_,by change 1 ≤ x.val.r.xs.size-x.val.i+1; omega⟩
  have eq := x.val.ended (stopped x.property)
  change Flow.End.mk (ok q x.val.result) (out q x.val.r x.val.result) x.val.r.mem = _
  rw [eq]; cases q <;> rfl

private theorem continuing (h : Cursor.continues q b) : validAt q (.loop (.more b)) := by
  intro x slots
  obtain ⟨on,test⟩ := active x.property
  have run : Cursor.continues q x.val.test := by rw [test]; exact h
  let next := x.val.next on run slots
  simp only [target,if_pos h]
  refine ⟨⟨_,node next⟩,rfl,?_,?_,?_⟩
  · exact congrArg (fun v => Flow.End.mk (ok q v) (out q x.val.r v) x.val.r.mem) (x.val.stays on run slots)
  · rw [present]
    change _ = (Flow.Site.mk q.pc (mid (reg (changeKey q b)) (reg .next) q) 0).eval ((values x.val).withSaved slots)
    rw [render,added _ test h]; rfl
  · change 1+(x.val.r.xs.size-(x.val.i+1)+1) ≤ x.val.r.xs.size-x.val.i+1
    unfold Cursor.active at on; omega

private theorem total : validAt .total (.loop (.more false)) := by
  intro x _
  obtain ⟨on,b⟩ := active x.property
  refine ⟨?_,by change 1 ≤ x.val.r.xs.size-x.val.i+1; omega⟩
  change Flow.End.mk (ok .total x.val.result) (out .total x.val.r x.val.result) x.val.r.mem = _
  rw [x.val.overflow on b]; rfl
private theorem found : validAt .find (.loop (.more true)) := by
  intro x _
  obtain ⟨on,b⟩ := active x.property
  refine ⟨?_,by change 1 ≤ x.val.r.xs.size-x.val.i+1; omega⟩
  change Flow.End.mk (ok .find x.val.result) (out .find x.val.r x.val.result) x.val.r.mem = _
  rw [x.val.found on b]; rfl
theorem sound (q : Operation) : (scheme q).soundFor true := by
  intro k
  rcases k with _ | (_ | b)
  · exact start
  · exact end_
  · cases q <;> cases b <;> first | exact total | exact found | exact continuing rfl

end Vive.Core.Reference.Library.WordSpan
