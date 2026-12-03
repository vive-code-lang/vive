-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Scope.Order

/-! Locate the winning occurrence by its ordinal. An omitted
    result implies that every source position lacks a match. -/
namespace ViveProofs.Parser.Family
namespace Scope

def Final (pick : α → β → Prop) (xs : List α) (v : β) :=
  ∃ i : Nat, ∃ x, xs[i]? = some x ∧ pick x v ∧ ∀ (j : Nat) y, i < j → xs[j]? = some y → Empty (pick y)

theorem last_iff : Last pick xs v ↔ Final pick xs v := by
  constructor
  · rintro ⟨pre,x,tail,rfl,hit,after_⟩
    refine ⟨pre.length,x,by simp,hit,?_⟩
    intro j y gt found
    have eq : j-pre.length = (j-pre.length-1)+1 := by omega
    rw [List.getElem?_append_right (by omega),eq,List.getElem?_cons_succ] at found
    exact after_ y (List.mem_of_getElem? found)
  · rintro ⟨i,x,mem,value,last⟩
    obtain ⟨live,eq⟩ := List.getElem?_eq_some_iff.mp mem
    have split_ := (List.take_append_drop i xs).symm
    rw [List.drop_eq_getElem_cons live,eq] at split_
    refine ⟨_,x,_,split_,value,?_⟩
    intro y present
    obtain ⟨k,place⟩ := List.mem_iff_getElem?.mp present
    rw [List.getElem?_drop] at place
    exact last _ y (by omega) place

theorem absent_iff : Absent pick xs ↔ Empty (Last pick xs) := by
  constructor
  · intro none_ _ hit
    obtain ⟨x,mem,val⟩ := hit.hit
    exact none_ x mem _ val
  · intro miss
    induction xs with
    | nil => simp [Absent]
    | cons x xs ih =>
      have tail := ih (fun y h => miss y (Last.cons_iff.mpr (.inl h)))
      have first : Empty (pick x) := fun y h => miss y (Last.cons_iff.mpr (.inr ⟨tail,h⟩))
      exact List.forall_mem_cons.mpr ⟨first,tail⟩

theorem search_iff : Search pick xs base v ↔ Prefer (Last pick xs) base v := by
  unfold Search Prefer
  rw [absent_iff]

end Scope

end ViveProofs.Parser.Family
