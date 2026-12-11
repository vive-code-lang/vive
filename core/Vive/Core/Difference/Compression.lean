-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Difference.Certificate

/-! Check a dense gap table, then retain only its changes. At each
    instruction, the last change at or before it gives its incoming facts. -/
namespace Vive.Core.GapPlan
open Vive.Analysis.Difference

namespace States

private abbrev Changes := Array (Nat × Option Facts)

@[inline] private def previous (xs : Changes) (cut : Nat) : Option Facts :=
  if cut == 0 then none else xs[cut-1]!.2

@[inline] private def push (s : States) (x : Option Facts) : States :=
  let changes := if previous s.changes s.changes.size == x then s.changes
    else s.changes.push (s.size,x)
  ⟨s.size+1,changes⟩

def ofArray (table : Array (Option Facts)) : States :=
  table.foldl push ⟨0,#[]⟩

private theorem previous_push (xs : Changes) (entry : Nat × Option Facts) (fits : k ≤ xs.size) :
    previous (xs.push entry) k = previous xs k := by
  by_cases zero : k = 0
  · simp [previous,zero]
  have inside : k-1 < xs.size := by omega
  have extended : k-1 < (xs.push entry).size := by simp; omega
  simp [previous,zero,getElem!_pos (xs.push entry) (k-1) extended,
    getElem!_pos xs (k-1) inside,Array.getElem_push_lt inside]

private structure Encodes (table : Array (Option Facts)) (n : Nat) (s : States) : Prop where
  size_eq : s.size = n
  bounded : ∀ j (hj : j < s.changes.size), s.changes[j].1 < n
  row : ∀ pc (h : pc < table.size), pc < n → ∃ k ≤ s.changes.size,
    (∀ j (hj : j < s.changes.size), s.changes[j].1 ≤ pc ↔ j < k) ∧ previous s.changes k = table[pc]

private theorem encodes (table : Array (Option Facts)) : Encodes table table.size (ofArray table) := by
  apply Array.foldl_induction (Encodes table)
  · exact ⟨rfl,by simp,by simp⟩
  intro ⟨i,hi⟩ ⟨n,xs⟩ ⟨size,bounded,row⟩
  dsimp only at size bounded row ⊢
  subst n
  unfold push
  dsimp only
  split
  · rename_i same
    refine ⟨rfl,fun j h => Nat.lt_succ_of_lt (bounded j h),?_⟩
    intro pc h lt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with old | rfl
    · exact row pc h old
    · refine ⟨xs.size,Nat.le_refl _,fun j hj => ?_,beq_iff_eq.mp same⟩
      exact iff_of_true (Nat.le_of_lt (bounded j hj)) hj
  · refine ⟨rfl,?_,?_⟩
    · intro j hj
      rw [Array.getElem_push]
      split
      · exact Nat.lt_succ_of_lt (bounded j _)
      · exact Nat.lt_succ_self _
    intro pc h lt
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp lt) with old | rfl
    · obtain ⟨k,fits,cut,hit⟩ := row pc h old
      refine ⟨k,by simp; omega,?_,(previous_push _ _ fits).trans hit⟩
      intro j hj
      rw [Array.getElem_push]
      split
      · exact cut _ _
      · simp only; omega
    · refine ⟨xs.size+1,by simp,?_,by
        have end_ : xs.size < (xs.push (pc,table[pc])).size := by simp
        simp [previous,getElem!_pos (xs.push (pc,table[pc])) xs.size end_]⟩
      intro j hj
      apply iff_of_true _ (by simpa using hj)
      rw [Array.getElem_push]
      split
      · exact Nat.le_of_lt (bounded j _)
      · exact Nat.le_refl _

/-- Binary search on the recorded changes recovers every original row,
    including unreachable positions. -/
theorem expand_ofArray (table : Array (Option Facts)) : (ofArray table).expand = table := by
  obtain ⟨size,_,row⟩ := encodes table
  refine Array.ext (by simp [expand,size]) ?_
  intro pc _ h
  obtain ⟨k,fits,cut,hit⟩ := row pc h h
  have splitAt : Analysis.partitionPoint (ofArray table).changes (·.1 ≤ pc) = k :=
    Analysis.partitionPoint_eq fits fun j h => by simpa using cut j h
  simpa [expand,atPC,previous,splitAt,size,Nat.not_le.mpr h] using hit

end States

def Certificate.compact (basis : Slice) (table : Array (Option Facts))
    (checked : Analysis.closedBy Facts.coveredBy {} (propagate (basis.project p)) table) : Certificate p :=
  ⟨basis,States.ofArray table,by rwa [States.expand_ofArray]⟩

end Vive.Core.GapPlan
