-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Visible
import ViveProofs.Diagnostics.FlowIssues.Walk
import ViveProofs.Diagnostics.SourceRows.Allocated
import ViveProofs.Diagnostics.SourceRows.Rejection
import ViveProofs.ControlFlow

/-! VC-018. The first rejection after successful declaration binding identifies the source and the actual issuing stage. -/
namespace ViveProofs.Diagnostics.FlowIssues
open Vive.Core

open Admission

def prepared (batch : Admission.Bodies) (raw : Body) := raw.elaborate batch.callees batch.withoutErr

abbrev VisitFailure (batch : Admission.Bodies) (w : Body) :=
  Failure batch.program w.input w.code batch.withoutErr (batch.plan w) (captureAt w.input w.code) false

inductive Issue (d : Proc) (batch : Admission.Bodies) (w : Body) (msg : String) : Prop where
  | entry (entry : Invalid w.input msg) (header : w.input.location = d.location)
  | instruction (failed : VisitFailure batch w msg) (row : Line) (ins : Instr)
      (source : SourceRows.Source d row) (atRow : w.input.body[failed.pc]? = some row)
      (atOp : w.code[failed.pc]? = some ins)
      (exact_ : msg = s!"{row.location}: {failed.first.cause.text w.input} ({w.input.sourceName}/{label w.input failed.pc}: {String.intercalate " " row.words})")

theorem issue_iff (batch : Admission.Bodies) (b : Body)
    (aligned : ControlFlow.Aligned b.decl b.code) (kept : SourceRows.Carries d b.input) :
    Check.flow batch.program b.input b.code batch.withoutErr (batch.plan b) = .error msg ↔ Issue d batch b msg := by
  rw [flow_iff _ _ _ _ _ aligned.toGraph]
  constructor
  · rintro (entry | visit)
    · obtain ⟨bad⟩ := entry
      exact .entry bad kept.location
    obtain ⟨f⟩ := visit
    obtain ⟨row,ins,loc,op,text⟩ := f.row (by simpa only [Body.input,bodyScope_body] using aligned.width.symm)
    exact .instruction f row ins (kept.rows row (Array.mem_of_getElem? loc)) loc op text
  intro issue
  cases issue with
  | entry e _ => exact .inl ⟨e⟩
  | instruction f => exact .inr ⟨f⟩

/-- A failing resolution phase, invalid initial loan, or the last
    actual visitor and its source row. -/
inductive Rejection (b : BoundBodies) (env : Imports) (d : Proc) (msg : String) : Prop where
  | resolve (ordinary : (d.nativeLeaf.isSome || d.isMethod) = false)
      (err : Diagnostics.Bodies.Failure b.source (Diagnostics.Cache.calls b env) b.methods d phase msg)
  | flow (ok : resolveBody b.source (Diagnostics.Cache.calls b env) b.methods d = .ok raw)
      (ordinary : ((prepared (b.batch env) raw).decl.nativeLeaf.isSome || (prepared (b.batch env) raw).decl.isMethod) = false)
      (err : Issue d (b.batch env) (prepared (b.batch env) raw) msg)

private theorem worker (ready : bindBodies p concrete env memo = .ok b) (mem : d ∈ b.locals)
    (read_ : resolveBody b.source (Diagnostics.Cache.calls b env) b.methods d = .ok raw)
    (normal : ((prepared (b.batch env) raw).decl.nativeLeaf.isSome || (prepared (b.batch env) raw).decl.isMethod) = false) :
    let w := prepared (b.batch env) raw
    ControlFlow.Aligned w.decl w.code := by
  have check := (bound_records ready).2.2
  have input := ControlFlow.resolution_worker (Check.local_decl (Check.declaration_local check mem)).1 read_
  let w := prepared (b.batch env) raw
  have valid : ControlFlow.Worker w.decl w.code := ControlFlow.elaboration_worker raw input
  rcases valid with ⟨h,_⟩|ok
  · rw [normal] at h; contradiction
  · exact ok

theorem inspect_iff (ready : bindBodies p concrete env memo = .ok b) (mem : d ∈ b.locals) :
    Cache.inspect b env none excluded d = .error msg ↔ Rejection b env d msg := by
  change Diagnostics.Bodies.inspect (b.batch env) (Diagnostics.Cache.calls b env) b.methods excluded d = .error msg ↔ _
  rw [Diagnostics.Bodies.inspect_error_iff]
  constructor
  · rintro (err|⟨raw,ok,normal,err⟩)
    · obtain ⟨ordinary,_,why⟩ := (Diagnostics.Bodies.resolve_error_iff _).mp err
      exact .resolve ordinary why
    exact .flow ok normal ((issue_iff _ _ (worker ready mem ok normal) (SourceRows.candidate ok)).mp err)
  intro err
  cases err with
  | resolve ordinary why => exact .inl ((Diagnostics.Bodies.resolve_error_iff _).mpr ⟨ordinary,_,why⟩)
  | flow ok normal why =>
    right
    exact ⟨_,ok,normal,(issue_iff _ _ (worker ready mem ok normal) (SourceRows.candidate ok)).mpr why⟩

/-- Complete attribution of the first body diagnostic in fresh
    admission, including the exact failing worklist state. -/
theorem first (ready : bindBodies p concrete env none = .ok b) (err : Bindings.First b env none excluded i msg) :
    ∃ d, b.locals[i]? = some d ∧ Rejection b env d msg := by
  obtain ⟨d,found,failed⟩ := err.item
  exact ⟨d,found,(inspect_iff ready (List.mem_of_getElem? found)).mp failed⟩

theorem preparation (ready : bindBodies p concrete env none = .ok b)
    (bad : prepareBindings p concrete env none excluded = .error msg) :
    ∃ i, Bindings.First b env none excluded i msg ∧ ∃ d, b.locals[i]? = some d ∧ Rejection b env d msg := by
  obtain ⟨i,issued⟩ := (Bindings.bound_error_iff b env none excluded).mp
    (by simpa [Admission.prepareBindings,ready,bind,Except.bind] using bad)
  exact ⟨i,issued,first ready issued⟩

theorem fromFiles (capture : files.modules = .ok modules) (decls : Vive.Frontend.declarations modules = .ok ds)
    (config : configure ds.program = .ok p) (ready : bindBodies p false {} none = .ok b)
    (bad : prepareBindings p false {} none {} = .error msg) :
    Vive.Compiler.fromFiles files configure = .error msg ∧
      ∃ i, Bindings.First b {} none {} i msg ∧ ∃ d, b.locals[i]? = some d ∧ Rejection b {} d msg := by
  obtain ⟨i,issued,body⟩ := preparation ready bad
  exact ⟨Bindings.fromFiles capture decls config ready issued,i,issued,body⟩

end ViveProofs.Diagnostics.FlowIssues
