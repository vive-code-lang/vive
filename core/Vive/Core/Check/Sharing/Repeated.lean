-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.CallTyping.Access
import Vive.Core.Check.Frames
import Vive.Core.Typing.Aliases

/-! Separation admits a repeated actual only at scalar positions
    or at byte views. Reborrowing preserves that classification. -/
namespace Vive.Core
open Typing

theorem ValueInputs.body_type (d : Proc) (i : Nat) :
    (bodyScope d).slots.toArray[i]!.ty = d.slots.toArray[i]!.ty := by
  have types := congrArg (fun xs : List Slot => xs.map (·.ty)) (Admission.bodyScope_layout d)
  simp only [Admission.layout,List.map_map,Function.comp_def,Admission.home_ty] at types
  have item := congrArg (fun xs : List Ty => xs[i]?) types
  simp only [List.getElem?_map] at item
  cases a : (bodyScope d).slots[i]? <;> cases b : d.slots[i]? <;> simp [a,b,getElem!_def] at item ⊢; exact item

namespace Typing

theorem repeated_call (entry : key ∈ repeated (.step (.call name ts args ws) y z)) :
    ∃ i j, ¬args.Nodup ∧ (i,j) ∈ args.zipIdx ∧ 1 < args.count i ∧ key = (name,j) := by
  simp only [repeated] at entry
  split at entry <;> try contradiction
  obtain ⟨⟨i,j⟩,pos,eq⟩ := List.mem_filterMap.mp entry
  simp [repeatedSlots] at eq
  exact ⟨i,j,by assumption,pos,eq.1,eq.2.symm⟩

private theorem places (arity : args.length = q.args.length) :
    (actuals q ts args windows).map (·.slot) = args := by
  unfold actuals
  simp only [List.map_map,Function.comp_def]
  change ((args.zip q.args).zipIdx.map (Prod.fst ∘ Prod.fst)) = args
  rw [←List.map_map,List.zipIdx_map_fst,List.map_fst_zip (by omega)]

private theorem compatible (eq : a.slot = b.slot) (pair : WindowActual.compatible a b) :
    a.formal.isScalar ∨ a.formal.isByteView := by
  simp [WindowActual.compatible,eq] at pair
  rcases pair with h | h
  · exact .inl h.1
  exact .inr h.1.1

private theorem classified (pairs : List.Pairwise (fun a b : WindowActual => a.compatible b) xs)
    (repeat_ : 1 < (xs.map WindowActual.slot).count i) :
    ∃ a ∈ xs, a.slot = i ∧ (a.formal.isScalar ∨ a.formal.isByteView) := by
  induction xs with
  | nil => simp at repeat_
  | cons a xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp pairs
    by_cases same : a.slot = i
    · have pos : 0 < (xs.map WindowActual.slot).count i := by simpa [same] using repeat_
      obtain ⟨b,here,also⟩ := List.mem_map.mp (List.count_pos_iff.mp pos)
      exact ⟨a,by simp,same,compatible (same.trans also.symm) (first b here)⟩
    have more : 1 < (xs.map WindowActual.slot).count i := by simpa [List.count_cons,same] using repeat_
    obtain ⟨b,member,fit⟩ := ih rest more
    exact ⟨b,List.mem_cons_of_mem _ member,fit⟩

theorem Application.repeated_type (ok : Application g q ts args windows) (repeat_ : 1 < args.count i) :
    (g.ty i).isScalar ∨ (g.ty i).isByteView := by
  obtain ⟨_,arity,_,_,_,_,accept,pairs⟩ := ok
  rw [←places (ts := ts) (windows := windows) arity] at repeat_
  obtain ⟨a,member,here,role⟩ := classified pairs repeat_
  rcases (accept a member).1 with same | borrow
  · rw [←here,same]
    exact role
  rw [here] at borrow
  obtain ⟨fmt,mutable_,_⟩ | ⟨_,_,typed⟩ := Ty.sharedView_cases borrow
  · rw [mutable_]; cases fmt <;> exact .inr rfl
  simp [typed,Ty.isScalar,Ty.isByteView] at role

end Typing
end Vive.Core

