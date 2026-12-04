-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Execution
import ViveProofs.Execution.Domains.Declared
import ViveProofs.HostEntry.Lexical

/-! Mathematical integer and Boolean postconditions for the actual public host report, expressed in the original linked declaration. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open ViveProofs.HostEntry

private theorem publish (status : Status d stop ok xs msg)
    (done : ∀ slots, stop = .returned true slots → ∃ r, @Domains.Parameters r rs d true slots) (success : ok = true) :
    Results d xs := by
  cases status with
  | success outputs =>
    obtain ⟨r,typed,values⟩ := done _ rfl
    exact values.outputs typed outputs
  | refusal | fault => contradiction

theorem report (proc : Prepared p name g q) (produced : Produced g name n) (ordinary : Typed.Unscheduled g)
    (tags : Typed.WordTags g.records) (seen : runHostObserved p name xs fuel policy = .ok (out,regions)) (success : out.ok) :
    Results q.decl out.outputs := by
  obtain ⟨args,m,stop,final,initial,ran,reported⟩ := proc.invokes.mp seen
  have forms := host_products produced.records
  have inputs := initial.inputs forms produced.typed proc.resolved
  have valid := (bound initial forms produced.typed proc.resolved).2
  have stores : Stores (ViveProofs.HostEntry.context (table g xs)) g m m :=
    ⟨initial.stores proc.interned,Pools.empty (by rw [initial.memory]; rfl)⟩
  apply publish (rs:=g.records) reported.status _ success
  rintro slots rfl
  unfold Typed.Unscheduled at ordinary
  have raw : Machine.exec g policy fuel (Machine.frame q args) [] m = .ok (.returned true slots,final) := by
    simpa [Scheduler.callable,ordinary] using ran
  obtain ⟨t,_,_,result⟩ := returned produced.typed produced.dispatch produced.instantiated produced.records tags
    (closed_supply g m) stores proc.resolved inputs valid (Provider.Execution.of_exec (host:=()) raw)
  exact ⟨t,result⟩

/-- For any actual successful report, each declared result appears
    at its own position with the declared name. Integer words encode
    values in their declared intervals, and Boolean words are bits. -/
theorem lexical (lib : Specialization.Library) (read : Vive.Frontend.fromFiles files = .ok source)
    (compiled : Vive.Compiler.fromFiles files = .ok p) (hit : d ∈ source.program.procs) (header : KeyLower.Ports.Entry d)
    (made : prepareHostEntry p d.name = .ok e) (fragment : ViveProofs.Typing.Producer.Fragment e.program)
    (ordinary : Typed.Unscheduled e.program) (tags : Typed.WordTags source.program.records)
    (seen : runHostObserved p d.name xs fuel policy = .ok (out,regions)) (success : out.ok) : Results d out.outputs ValueOf := by
  have prep := Prepared.checked made
  obtain ⟨n,derived⟩ := prep.fromFiles lib compiled fragment ordinary
  have params := lexical_parameters read compiled hit header made
  have values := (report prep derived ordinary (declared_tags read compiled made tags) seen success).source params
  exact values.declared (CoreSyntax.Types.Intervals.fromFiles read hit) params.formals prep.signature

/-- Complete serial behavior at the original public declaration, including the
    mathematical result refinements on success and the exact fuel diagnostic. -/
theorem run (lib : Specialization.Library) (read : Vive.Frontend.fromFiles files = .ok source)
    (compiled : Vive.Compiler.fromFiles files = .ok p) (hit : d ∈ source.program.procs) (header : KeyLower.Ports.Entry d)
    (made : prepareHostEntry p d.name = .ok e) (fragment : ViveProofs.Typing.Producer.Fragment e.program)
    (ordinary : Typed.Unscheduled e.program) (tags : Typed.WordTags source.program.records)
    (valid : ValidInputs source.program.records d.args xs) :
    runHostObserved p d.name xs fuel policy = .error "value execution exhausted its instruction fuel" ∨
      ∃ report regions, runHostObserved p d.name xs fuel policy = .ok (report,regions) ∧
        DeclaredRun source.program.records d e xs fuel policy report regions ∧ (report.ok → Results d report.outputs ValueOf) := by
  rcases run_public (fuel:=fuel) (policy:=policy) lib read compiled hit header made fragment ordinary tags valid with failure|⟨report,regions,seen,trace⟩
  · exact .inl failure
  exact .inr ⟨report,regions,seen,trace,lexical lib read compiled hit header made fragment ordinary tags seen⟩

end ViveProofs.Execution.Domains
