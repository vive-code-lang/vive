-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SliceIssues.Groups
import ViveProofs.Diagnostics.Signatures.Providers
import ViveProofs.Diagnostics.Signatures.Expansion
import Vive.Compiler.Check

/-! Attach every rejected adapter request to its original signature, operation or binding. -/
namespace ViveProofs.Diagnostics.SliceIssues
open Vive.Core

open ExclusiveSlices Signatures

/-- A signature, source row or explicit method binding identified by
    its location in the original declaration inventory. -/
inductive Anchor (p : Program) (loc : String) : Prop
  | procedure (has : d ∈ p.procs) (site : Position d loc)
  | binding (has : b ∈ p.bindings) (site : b.location = loc)

def Reported (p : Program) (msg : String) := ∃ loc why, Anchor p loc ∧ msg = report loc why

theorem Issue.anchor {f : Request α} (stop : Issue f p.procs start msg) : Anchor p stop.line.location :=
  .procedure stop.operation.1 (.row (Array.mem_of_getElem? stop.operation.2))

theorem Rejected.location (h : Rejected p scope msg) : Reported p msg := by
  cases h with
  | pair stop => exact ⟨_,_,stop.anchor,stop.issued⟩
  | edit _ stop => exact ⟨_,_,stop.anchor,stop.issued⟩
  | binding _ _ stop =>
    obtain ⟨b,why,idx,_,text⟩ := stop.causeOf
    exact ⟨_,_,.binding (List.mem_of_getElem? idx) rfl,text⟩
  | rewrite _ _ _ stop =>
    obtain ⟨d,hit,bad⟩ := stop.item
    have mem := List.mem_of_getElem? hit
    rcases group bad with ⟨why,text⟩ | ⟨spans,i,row⟩
    · exact ⟨_,_,.procedure mem (.inl rfl),text⟩
    · obtain ⟨line,why,here,_,text⟩ := row.causeOf
      exact ⟨_,_,.procedure mem (.row (Array.mem_of_getElem? here)),text⟩

open Admission

structure Input (p : Program) (concrete : Bool) (headers : List Proc) (out : Program) where
  expanded : List Proc
  expansion : p.procs.mapM (expandInput concrete) = .ok expanded
  forwarded : Check.parallelProviders {p with procs := expanded} headers = .ok out

theorem Input.position (input : Input p concrete hs out) (hit : d ∈ out.procs) (pos : Position d loc) :
    ∃ orig ∈ p.procs, Position orig loc := by
  obtain ⟨src,has,at_⟩ := ((providerResult input.forwarded).family d hit).source pos
  obtain ⟨source,member,old⟩ := Result.mapM_produced input.expansion has
  exact ⟨source,member,(retainedInput old).position at_⟩

theorem Input.original (input : Input p concrete hs out) (anchor : Anchor out loc) : Anchor p loc := by
  cases anchor with
  | procedure hit pos =>
    obtain ⟨source,mem,here⟩ := input.position hit pos
    exact .procedure mem here
  | binding hit pos =>
    rw [(providerResult input.forwarded).bindings] at hit
    exact .binding hit pos

theorem Input.reported (input : Input p concrete hs out) (h : Rejected out scope msg) : Reported p msg := by
  obtain ⟨loc,why,source,text⟩ := h.location
  exact ⟨loc,why,input.original source,text⟩

theorem lower_local (err : ExclusiveSlices.lower p = .error msg) :
    ProcedureScope.bind p.procs = .error msg ∨ ∃ scope, ProcedureScope.bind p.procs = .ok scope ∧ Rejected p scope msg := by
  cases lower_error err with
  | declarations h => exact .inl h
  | imports _ h => contradiction
  | select install attach issue => cases attach; exact .inr ⟨_,install,issue⟩

/-- Ordered choice with the origin preserved through staging and
    joined-provider expansion, before final binding and body checks. -/
inductive Encounter (p : Program) (msg : String) : Prop
  | input (first : FirstError (expandInput false) p.procs i msg)
  | providers (read : p.procs.mapM (expandInput false) = .ok forms)
      (err : Check.parallelProviders {p with procs := forms} [] = .error msg)
  | scope (input : Input p false [] parallel_) (bad : ExclusiveSlices.lower parallel_ = .error msg)
      (err : ProcedureScope.bind parallel_.procs = .error msg)
  | rejected (input : Input p false [] parallel_) (bound : ProcedureScope.bind parallel_.procs = .ok scope)
      (bad : ExclusiveSlices.lower parallel_ = .error msg) (reason : Rejected parallel_ scope msg) (site : Reported p msg)
  | later (input : Input p false [] parallel_) (done : ExclusiveSlices.lower parallel_ = .ok out)

private theorem binding (err : bindBodies p false {} none = .error msg) : Encounter p msg := by
  rcases (bind_error _ _).mp err with bad | ⟨expanded,read,err⟩
  · obtain ⟨i,stop⟩ := (list_error_iff ..).mp bad
    exact .input stop
  rcases (bind_error _ _).mp err with bad | ⟨parallel_,made,err⟩
  · exact .providers read bad
  have input : Input p false [] parallel_ := ⟨expanded,read,made⟩
  rcases (bind_error _ _).mp err with bad | ⟨_,done,_⟩
  · rcases lower_local bad with err | ⟨scope,ok,reason⟩
    · exact .scope input bad err
    · exact .rejected input ok bad reason (input.reported reason)
  · exact .later input done

private theorem complete (ok : bindBodies p false {} none = .ok out) : Encounter p msg := by
  obtain ⟨expanded,read,done⟩ := Result.bind_ok ok
  obtain ⟨parallel_,made,done⟩ := Result.bind_ok done
  obtain ⟨_,done,_⟩ := Result.bind_ok done
  exact .later ⟨expanded,read,made⟩ done

theorem encounter (err : Vive.Core.check p = .error msg) : Encounter p msg := by
  rcases (bind_error _ _).mp err with bad | ⟨_,done,_⟩
  · rcases (bind_error _ _).mp bad with err | ⟨_,done,_⟩
    · exact binding err
    · exact complete done
  obtain ⟨_,done,_⟩ := Result.bind_ok done
  exact complete done

private theorem load_eq (files : Vive.Source.Files) :
    Vive.Compiler.fromFiles files = (Vive.Frontend.fromFiles files >>= fun d => Vive.Core.check d.program) := by
  simp only [Vive.Compiler.fromFiles,Vive.Compiler.check,Vive.Frontend.fromFiles,pure_bind,bind_assoc]

theorem fromFiles (err : Vive.Compiler.fromFiles files = .error msg) :
    Vive.Frontend.fromFiles files = .error msg ∨
      ∃ d, Vive.Frontend.fromFiles files = .ok d ∧ Vive.Core.check d.program = .error msg ∧ Encounter d.program msg := by
  rw [load_eq] at err
  rcases (bind_error _ _).mp err with err | ⟨d,loaded,bad⟩
  · exact .inl err
  · exact .inr ⟨d,loaded,bad,encounter bad⟩

theorem propagate (read : Vive.Frontend.fromFiles files = .ok ds) (input : Input ds.program false [] merged)
    (err : ExclusiveSlices.lower merged = .error msg) : Vive.Compiler.fromFiles files = .error msg := by
  have failed : bindBodies ds.program false {} none = .error msg := by
    apply (bind_error _ _).mpr
    refine .inr ⟨_,input.expansion,?_⟩
    apply (bind_error _ _).mpr
    refine .inr ⟨_,input.forwarded,?_⟩
    exact (bind_error _ _).mpr (.inl err)
  rw [load_eq,read]
  change Vive.Core.check ds.program = .error msg
  apply (bind_error _ _).mpr
  exact .inl ((bind_error _ _).mpr (.inl failed))

/-- Once the source is loaded and its scope established, the first
    rejected adapter produces the public diagnostic verbatim. -/
theorem selected (read : Vive.Frontend.fromFiles files = .ok ds) (input : Input ds.program false [] merged)
    (scopeOK : ProcedureScope.bind merged.procs = .ok scope) (err : ExclusiveSlices.lower merged = .error msg) :
    Rejected merged scope msg ∧ Reported ds.program msg ∧ Vive.Compiler.fromFiles files = .error msg := by
  rcases lower_local err with bad | ⟨s,found,why⟩
  · rw [scopeOK] at bad; contradiction
  cases Except.ok.inj (scopeOK.symm.trans found)
  exact ⟨why,input.reported why,propagate read input err⟩

end ViveProofs.Diagnostics.SliceIssues
