-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SliceIssues.Order
import ViveProofs.Diagnostics.Instructions
import Vive.Core.ExclusiveSlices

/-! First rejection of the production adapter discovery at its procedure and instruction index. -/
namespace ViveProofs.Diagnostics.SliceIssues
open Vive.Core

open ExclusiveSlices
open Instructions (visit visit_eq)

abbrev Request (α : Type) := Proc → α → Line → Result α

def marked (f : Request α) (d : Proc) (s : α) (line : Line) := Check.atSource line.location (f d s line)
def section_ (f : Request α) (s : α) (d : Proc) := d.body.toList.foldlM (marked f d) s

theorem sequence (f : Request α) (ps : List Proc) (start : α) : discover ps start f = ps.foldlM (section_ f) start := by
  unfold discover
  simp only [bind_pure]
  change forIn ps start (visit (fun s d => forIn d.body s (visit (marked f d)))) = _
  rw [visit_eq]
  simp only [←Array.forIn_toList,visit_eq]
  rfl

def report (location why : String) := s!"{location}: {why}"

theorem atSource_iff (r : Result α) : Check.atSource loc r = .error msg ↔ ∃ cause, r = .error cause ∧ msg = report loc cause := by
  cases r <;> simp [Check.atSource,Except.mapError,report,eq_comm]

/-- A cause, its operation, and both state transitions leading to it. -/
structure Issue (f : Request α) (ps : List Proc) (start : α) (msg : String) where
  index : Nat
  proc : Proc
  entry : α
  declaration : Stopped (section_ f) ps start index proc entry msg
  pc : Nat
  line : Line
  state : α
  instruction : Stopped (marked f proc) proc.body.toList entry pc line state msg
  cause : String
  rejected : f proc state line = .error cause
  issued : msg = report line.location cause

theorem discover_iff : discover ps start f = .error msg ↔ Nonempty (Issue f ps start msg) := by
  rw [sequence]
  constructor
  · intro failed
    obtain ⟨i,d,entry,decl⟩ := stopped failed
    obtain ⟨j,l,state,row⟩ := stopped decl.cause
    obtain ⟨why,err,rendered⟩ := (atSource_iff _).mp row.cause
    exact ⟨⟨i,d,entry,decl,j,l,state,row,why,err,rendered⟩⟩
  · rintro ⟨h⟩
    exact h.declaration.result

namespace Issue

variable {f : Request α} (issue : Issue f ps start msg)

theorem operation : issue.proc ∈ ps ∧ issue.proc.body[issue.pc]? = some issue.line :=
  ⟨List.mem_of_getElem? issue.declaration.item,by simpa using issue.instruction.item⟩

theorem unique (other : Issue f ps start msg) : issue = other := by
  obtain ⟨i,d,entry,decl,j,l,state,row,why,err,_⟩ := issue
  obtain ⟨i',d',entry',decl',j',l',state',row',why',err',_⟩ := other
  obtain ⟨rfl,rfl,rfl,_⟩ := decl.unique decl'
  obtain ⟨rfl,rfl,rfl,_⟩ := row.unique row'
  cases Except.error.inj (err.symm.trans err')
  rfl

end Issue

end ViveProofs.Diagnostics.SliceIssues
