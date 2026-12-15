-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SliceIssues.Scan

/-! The source causes of discovery failures, from malformed names to incompatible resident exit masks. -/
namespace ViveProofs.Diagnostics.SliceIssues
open Vive.Core

open ExclusiveSlices

theorem bind_error (x : Result α) (f : α → Result β) :
    (x >>= f) = .error msg ↔ x = .error msg ∨ ∃ a, x = .ok a ∧ f a = .error msg := by
  cases x <;> simp [bind,Except.bind]

/-- An invalid target token or an unsuccessful lookup at the recorded call site. -/
inductive Target (scope : ProcedureScope) (d : Proc) (line : Line) (target : String) (why : String) : Prop where
  | token (bad : nameArg target = .error why)
  | lookup (name : nameArg target = .ok (spelling,args)) (unknown : scope.resolveAt d.layoutSite line.issuedIn spelling = .error why)

def PairIssue (scope : ProcedureScope) (d : Proc) (line : Line) (msg : String) :=
  ∃ op arg parent rest, line.words = op :: arg :: parent :: rest ∧
    (op = "split.call" ∨ op = "ranges.call" ∨ op = "window.call") ∧
    (Target scope d line arg msg ∨ ∃ name ts callee slot, nameArg arg = .ok (name,ts) ∧
      scope.resolveAt d.layoutSite line.issuedIn name = .ok callee ∧ slot ∈ callee.args ∧
      slot.live = false ∧ slot.name ∈ callee.no ∧ msg = missingOutput slot)

def forPair (scope : ProcedureScope) :=
  onRequest (fun d => pairOperands? (children d)) (pairRequest scope)

def forEdit (records : List Record) (scope : ProcedureScope) (n : Names) (stem : String) :=
  onRequest (fun _ => editOperands?) (editRequest records scope n stem)

private theorem selected (bad : onRequest select apply d state line = .error msg) :
    ∃ key, select d line = some key ∧ apply d line state key = .error msg := by
  unfold onRequest at bad
  split at bad <;> try contradiction
  exact ⟨_,by assumption,bad⟩

theorem pair_cause {d : Proc} {line : Line} (h : forPair scope d state line = .error msg) :
    PairIssue scope d line msg := by
  obtain ⟨key,pick,h⟩ := selected h
  simp only [pairOperands?,pure_bind] at pick
  split at pick <;> try contradiction
  rename_i op arg parent rest text
  have shape : ∃ form, key = (form,arg) ∧ (op = "split.call" ∨ op = "ranges.call" ∨ op = "window.call") := by
    split at pick <;> try contradiction
    all_goals exact ⟨_,(Option.some.inj pick).symm,by simp_all⟩
  obtain ⟨form,rfl,active⟩ := shape
  refine ⟨op,arg,parent,rest,congrArg Vive.Source.Instruction.words text,active,?_⟩
  simp only [pairRequest] at h
  rcases (bind_error _ _).mp h with bad | ⟨⟨n,args⟩,read,h⟩
  · exact .inl (.token bad)
  rcases (bind_error _ _).mp h with bad | ⟨callee,found,h⟩
  · exact .inl (.lookup read bad)
  cases got : freshRefusal? callee with
  | none => rw [got] at h; contradiction
  | some slot =>
    rw [got] at h
    have live := List.find?_some got
    simp [Proc.liveOnExit] at live
    exact .inr ⟨n,args,callee,slot,read,found,List.mem_of_find?_eq_some got,live.1,live.2,(Except.error.inj h).symm⟩

/-- The accepted target has an incompatible resident signature. -/
inductive Signature : Proc → String → Prop where
  | noArgument (empty : d.args = []) : Signature d "edit.call requires a resident parameter"
  | notResident (args : d.args = a :: rest)
      (invalid : ¬(d.nativeLeaf = none ∧ d.isMethod = false ∧ children d = [])) :
      Signature d "edit.call requires an ordinary checked resident procedure"
  | exits (args : d.args = a :: rest) (valid : d.nativeLeaf = none ∧ d.isMethod = false ∧ children d = [])
      (mask : ¬(a.live ∧ a.name ∈ d.yes ∧ a.name ∈ d.no ∧ ∀ s ∈ rest, s.live ∨ s.name ∉ d.no)) :
      Signature d "edit.call must retain the resident on both exits and add no outputs on refusal"

theorem worker_cause (h : editWorker n name symbol d kind = .error msg) : Signature d msg := by
  simp only [editWorker,pure_bind] at h
  split at h
  · rename_i a rest args
    split at h
    · rename_i valid
      split at h
      · cases kind <;> contradiction
      · rename_i mask
        cases h
        exact .exits args (by simpa [and_assoc] using valid) (by simpa [Std.HashSet.contains_ofList, and_assoc] using mask)
    · rename_i bad
      cases h
      exact .notResident args (by simpa [and_assoc] using bad)
  · rename_i empty
    cases h
    exact .noArgument (by cases he : d.args with
      | nil => rfl
      | cons x xs => exact (empty x xs he).elim)

def EditIssue (records : List Record) (scope : ProcedureScope) (d : Proc) (seen : Editors) (line : Line) (msg : String) :=
  ∃ target parent rest, line.words = "edit.call" :: target :: parent :: rest ∧
    (Target scope d line target msg ∨ ∃ spelling args callee,
      nameArg target = .ok (spelling,args) ∧ scope.resolveAt d.layoutSite line.issuedIn spelling = .ok callee ∧
      ¬seen.1.contains (callee.name,editOwner records d parent) ∧ Signature callee msg)

theorem edit_cause (h : forEdit records scope n stem d state line = .error msg) :
    EditIssue records scope d state line msg := by
  obtain ⟨⟨arg,parent⟩,pick,h⟩ := selected h
  obtain ⟨rest,text⟩ := edit_operands pick
  simp only [editRequest,pure_bind] at h
  refine ⟨arg,parent,rest,text,?_⟩
  rcases (bind_error _ _).mp h with bad | ⟨⟨spelling,args⟩,name,h⟩
  · exact .inl (.token bad)
  rcases (bind_error _ _).mp h with bad | ⟨callee,found,h⟩
  · exact .inl (.lookup name bad)
  obtain ⟨keys,workers⟩ := state
  dsimp only at h
  split at h <;> try contradiction
  rename_i fresh
  rcases (bind_error _ _).mp h with bad | ⟨_,_,h⟩
  · exact .inr ⟨_,_,_,name,found,fresh,worker_cause bad⟩
  · contradiction

def BindingIssue (scope : ProcedureScope) (b : MethodBinding) (msg : String) :=
  scope.resolveBinding b.origin b.method b.methodIssuer? = .error msg ∨
    ∃ d, scope.resolveBinding b.origin b.method b.methodIssuer? = .ok d ∧ children d ≠ [] ∧ scope.resolveBinding b.origin b.target b.targetIssuer? = .error msg

theorem binding_cause (h : boundTargets scope b = .error msg) : BindingIssue scope b msg := by
  simp only [boundTargets,pure_bind] at h
  rcases (bind_error _ _).mp h with bad | ⟨d,found,h⟩
  · exact .inl bad
  split at h <;> try contradiction
  rename_i used
  rcases (bind_error _ _).mp h with bad | ⟨q,_,h⟩
  · exact .inr ⟨d,found,by simpa using used,bad⟩
  · contradiction

end ViveProofs.Diagnostics.SliceIssues
