-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Profiles
import Vive.Compiler.Correspondence.Lexical.Layout

/-! Occupied-place metadata suggests which temporary result slots are
    vacant at each boundary. The validator establishes every vacancy
    at entry and on the incoming edges before relying on it. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def Worker.vacancies (w : Worker) (pc : Nat) : List Nat :=
  let destinations := w.proc.code.toList.filterMap fun instr =>
    match instr with
    | .step (.call _ _ args _) .. => args.getLast?
    | _ => none
  if w.proc.decl.locals.all (·.byteSource.isNone) then
    destinations.eraseDups.filter fun i => w.output < i && i < w.proc.decl.slots.length && !w.proc.occupiedAt pc i
  else []

theorem Worker.bounds (hit : i ∈ Worker.vacancies w pc) :
    (w.output < i ∧ i < w.proc.decl.slots.length) ∧ VacantLocals w.proc w.proc.decl.locals.length := by
  simp only [Worker.vacancies] at hit
  split at hit
  · obtain ⟨_,ok⟩ := List.mem_filter.mp hit
    exact ⟨by simpa using (Bool.and_eq_true_iff.mp ok).1, rfl, by assumption⟩
  · cases hit

def vacant (slots : Slots) (indices : List Nat) := ∀ i ∈ indices, slots[i]? = some none

def State.vacancies (s : State) (indices : List Nat) : State :=
  {s with bank := fun i => if i ∈ indices then .vacant else s.bank i}

theorem State.Valid.vacancies {s : State} (ok : s.Valid v slots width) (h : vacant slots indices) :
    (s.vacancies indices).Valid v slots width :=
  ⟨ok.facts,fun i => by
    simp only [State.vacancies]; split
    · exact h _ (by assumption)
    · exact ok.bank i,ok.size⟩

def vacancy (s : State) (dst : Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → slots[dst]? = some none)) :=
  match h : s.bank dst with
  | .vacant => .ok ⟨fun hv => by have := hv.bank dst; simpa [h,Cell.holds] using this⟩
  | _ => .error s!"required vacant slot {dst}"

def checkVacant (s : State) (indices : List Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → vacant slots indices)) := do
  let ok ← verifyAll (vacancy s) indices
  return ⟨fun hv i hi => ok.down i hi hv⟩

end Vive.Compiler.Correspondence.Lexical
