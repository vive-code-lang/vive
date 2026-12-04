-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Dispatch.Rows

/-! The two blocks for target i occupy offsets 2i and 2i+1.
    Their symbolic edges retain the original order and return modes. -/
namespace ViveProofs.CoreSyntax.Dispatch
open Vive.Core
open Vive.Core.Check.Dispatch (expand)
open Vive.Source (Dispatch)

theorem cases_length (xs) : (casesOf d pc site cut xs).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [casesOf,List.flatMap_cons,List.length_append,List.length_cons,List.length_nil] at *
    omega

theorem length : (rows d pc site cut).length = 2 * d.targets.length + (if d.transfer.isTail then 2 else 0) := by
  simp only [rows,List.length_append,cases_length,List.length_zipIdx,returns]
  split <;> rfl

theorem endings : (rows d pc site cut).drop (2 * d.targets.length) = returns d pc site := by
  have len := cases_length (pc := pc) (d := d) (site := site) (cut := cut) d.targets.zipIdx
  rw [List.length_zipIdx] at len
  simp [rows,←len]

private theorem slots (hit : (xs : List (String × Nat))[i]? = some (name,n)) :
    (casesOf d pc site cut xs)[2*i]? = some (test d pc site n) ∧
    (casesOf d pc site cut xs)[2*i+1]? = some (arm d pc site cut name n) := by
  induction xs generalizing i with
  | nil => simp at hit
  | cons x xs ih =>
    cases i with
    | zero => cases Option.some.inj hit; exact ⟨rfl,rfl⟩
    | succ i =>
      have prev := ih (i := i) hit
      simpa [casesOf,Nat.mul_succ] using prev

theorem pair (hit : d.targets[i]? = some name) :
    (rows d pc site cut)[2*i]? = some (test d pc site i) ∧
    (rows d pc site cut)[2*i+1]? = some (arm d pc site cut name i) := by
  have target : d.targets.zipIdx[i]? = some (name,i) := by simp [List.getElem?_zipIdx,hit]
  obtain ⟨a,b⟩ := slots (pc := pc) (d := d) (site := site) (cut := cut) target
  rw [rows,List.getElem?_append_left (List.getElem?_eq_some_iff.mp a).1,
    List.getElem?_append_left (List.getElem?_eq_some_iff.mp b).1]
  exact ⟨a,b⟩

theorem opcode (run : expand scope p pc site = .ok out) (at_ : b ∈ out) :
    b.line.words.head? ∈ [some "eq",some "call",some "return"] := by
  by_cases h : Indexed site.words
  · obtain ⟨d,c,_,_,layout⟩ := (expanded_iff h).mp run
    have member : b ∈ rows d pc site c := by simpa [←layout] using at_
    rcases List.mem_append.mp member with cases_ | ending
    · obtain ⟨⟨x,i⟩,_,row⟩ := List.mem_flatMap.mp cases_
      simp only [List.mem_cons,List.not_mem_nil,or_false] at row
      rcases row with rfl|rfl <;> simp [test,arm,Line.words,Vive.Source.Instruction.words]
    · simp only [returns] at ending
      split at ending <;> simp at ending
      rcases ending with rfl|rfl <;> simp [Line.words,Vive.Source.Instruction.words]
  · rw [skipped h] at run
    cases run
    simp at at_

end ViveProofs.CoreSyntax.Dispatch
