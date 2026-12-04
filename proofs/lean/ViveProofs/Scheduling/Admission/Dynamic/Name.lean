-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Program

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core

namespace Virtual

def marker := "@launch"

private def calls : Instr → Option String
  | .step (.call name ..) .. => some name
  | _ => none

private def identifiers (p : Checked) := p.procs.flatMap fun q => q.decl.name :: q.code.toList.filterMap calls

private def width : List String → Nat
  | [] => 0
  | x :: xs => max x.length (width xs)

private theorem bound {x : String} (mem : x ∈ xs) : x.length ≤ width xs := by
  induction xs with
  | nil => contradiction
  | cons k tail ih =>
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Keep the synthetic supplier distinct from existing workers
    and the targets of every call in the selected graph. -/
def symbol (p : Checked) :=
  let existing := identifiers p
  if existing.contains marker then String.mk (List.replicate (width existing+1) '@') else marker

private theorem absent (p : Checked) : symbol p ∉ identifiers p := by
  unfold symbol
  dsimp only
  split
  · intro h
    have lt := bound h
    change (List.replicate (width (identifiers p)+1) '@').length ≤ width (identifiers p) at lt
    rw [List.length_replicate] at lt
    omega
  · exact fun h => by have := List.contains_iff_mem.mpr h; contradiction

theorem vacant (p : Checked) : p.findProc? (symbol p) = none := by
  rw [Checked.findProc?_eq]
  cases got : p.procs.find? (fun q => q.decl.name == symbol p) with
  | none => rfl
  | some q =>
    have key : q.decl.name = symbol p := by simpa using List.find?_some got
    exact (absent p (List.mem_flatMap.mpr ⟨q,List.mem_of_find?_eq_some got,by simp [key]⟩)).elim

theorem reserved {p : Checked} {q : CheckedProc} {pc : Nat} (mem : q ∈ p.procs)
    (hit : q.code[pc]? = some (.step (.call name ts args ws) y n)) : name ≠ symbol p := by
  intro eq
  apply absent p
  apply List.mem_flatMap.mpr
  refine ⟨q,mem,List.mem_cons_of_mem _ (List.mem_filterMap.mpr ?_)⟩
  have select_ : q.code.toList[pc]? = some (.step (.call name ts args ws) y n) := by simpa using hit
  exact ⟨_,List.mem_of_getElem? select_,congrArg some eq⟩

end Virtual

end ViveProofs.Scheduling.Admission.Dynamic
