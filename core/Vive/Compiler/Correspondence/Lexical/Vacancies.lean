-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Certification.Traversal
import Vive.Compiler.Correspondence.Lexical.Profiles
import Vive.Compiler.Correspondence.Lexical.Layout
import Vive.Compiler.Correspondence.Lexical.Initial

/-! Occupied-place metadata suggests which temporary result slots are
    vacant at each boundary. The validator establishes every vacancy
    at entry and on the incoming edges before relying on it. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core Core.Reference

def Worker.vacancies (w : Worker) (pc : Nat) : List Nat :=
  let destinations := w.proc.code.toList.zipIdx.flatMap fun (instr,site) =>
    match instr with
    | .step (.call _ _ args _) .. => args.filter (!w.proc.occupiedAt site ·)
    | _ => []
  destinations.eraseDups.filter fun i => Initial.empty w.proc (w.output+w.width) i && !w.proc.occupiedAt pc i

theorem Worker.holes {w : Worker} {args : Slots} (n : args.size = w.output + w.width) :
    vacant (entrySlots w.proc args) (Worker.vacancies w pc) := by
  intro i hi
  unfold Worker.vacancies at hi
  have fresh := (Bool.and_eq_true_iff.mp (List.mem_filter.mp hi).2).1
  apply Initial.vacancy
  rw [n]; exact fresh

def State.vacancies (s : State) (indices : List Nat) : State :=
  {s with bank := Bank.ofFn s.bank.cells.size fun i => if i ∈ indices then .vacant else s.bank i}

theorem State.Valid.vacancies {s : State} (ok : s.Valid v slots width) (h : vacant slots indices) :
    (s.vacancies indices).Valid v slots width :=
  ⟨ok.facts,Bank.ofFn_holds (f := fun i => if i ∈ indices then .vacant else s.bank i) (fun i => by
    dsimp only; split
    · exact h _ (by assumption)
    · exact ok.bank i),ok.size,ok.measured⟩

def vacancy (s : State) (dst : Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → slots[dst]? = some none)) :=
  match h : s.bank dst with
  | .vacant => .ok ⟨fun hv => by have := hv.bank dst; simpa [h,Cell.holds] using this⟩
  | _ => .error s!"required vacant slot {dst}"

def checkVacant (s : State) (indices : List Nat) :
    Result (PLift (∀ {v slots width}, s.Valid v slots width → vacant slots indices)) := do
  let ok ← Certification.all (vacancy s) indices
  return ⟨fun hv i hi => ok.down i hi hv⟩

end Vive.Compiler.Correspondence.Lexical
