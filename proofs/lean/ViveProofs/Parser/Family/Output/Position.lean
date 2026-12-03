-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std

/-! Locate an element in a concatenation by the number of
    elements emitted by the preceding groups. -/
namespace ViveProofs.Parser.Family
namespace Output

def Position (rows : α → List β) (events : List α) (i : Nat) (r : β) :=
  ∃ before event after_ j, events = before ++ event :: after_ ∧
    i = (before.flatMap rows).length + j ∧ (rows event)[j]? = some r

theorem position_iff {rows : α → List β} {events : List α} {i : Nat} :
    (events.flatMap rows)[i]? = some r ↔ Position rows events i r := by
  constructor
  · intro hit
    induction events generalizing i with
    | nil => simp at hit
    | cons e es ih =>
      rw [List.flatMap_cons] at hit
      by_cases first : i < (rows e).length
      · rw [List.getElem?_append_left first] at hit
        exact ⟨[],e,es,i,rfl,by simp,hit⟩
      · rw [List.getElem?_append_right (by omega)] at hit
        obtain ⟨before,x,tail,j,rfl,idx,found⟩ := ih hit
        exact ⟨e::before,x,tail,j,rfl,by rw [List.flatMap_cons,List.length_append]; omega,found⟩
  · rintro ⟨before,x,tail,j,rfl,rfl,hit⟩
    have live := (List.getElem?_eq_some_iff.mp hit).1
    rw [List.flatMap_append,List.flatMap_cons,List.getElem?_append_right (by omega),
      Nat.add_sub_cancel_left,List.getElem?_append_left live]
    exact hit

end Output

end ViveProofs.Parser.Family
