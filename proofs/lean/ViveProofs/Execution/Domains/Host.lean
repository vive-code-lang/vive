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

/-- A root whose forced image consists of interpreted workers. -/
def AssemblyFree (p : Checked) (name : String) :=
  ∀ g, lowerKeys p name = .ok g → ∀ q ∈ g.procs, ¬q.decl.isAssembly

private theorem original (prep : Prepared p name g q) (plain : AssemblyFree p name) : lowerKeys p name = .ok g := by
  obtain ⟨before,lower,rfl⟩ := prep.specialized
  have each (qs : List CheckedProc) (ok : ∀ q ∈ qs, ¬q.decl.isAssembly) : qs.map CheckedProc.declineAssembly = qs := by
    induction qs with
    | nil => rfl
    | cons q qs ih =>
      rw [List.map_cons,q.assembly_kept (ok _ (.head _)),ih (fun _ m => ok _ (.tail _ m))]
  simpa [Checked.declineAssembly,each _ (plain _ lower)] using lower

/-- Source-derived public execution for a retained image with no
    assembly fallback. The compiler issues all typing evidence. -/
theorem run_issued (lib : Specialization.Library) (read : Vive.Frontend.fromFiles files = .ok source)
    (compiled : Vive.Compiler.fromFiles files = .ok p) (hit : d ∈ source.program.procs) (header : KeyLower.Ports.Entry d)
    (made : prepareHostEntry p d.name = .ok e) (plain : AssemblyFree p d.name)
    (ordinary : Typed.Unscheduled e.program) (tags : Typed.WordTags source.program.records)
    (valid : ValidInputs source.program.records d.args xs) :
    runHostObserved p d.name xs fuel policy = .error "value execution exhausted its instruction fuel" ∨
      ∃ report regions, runHostObserved p d.name xs fuel policy = .ok (report,regions) ∧
        DeclaredRun source.program.records d e xs fuel policy report regions ∧ (report.ok → Results d report.outputs ValueOf) := by
  have prep := Prepared.checked made
  have params := lexical_parameters read compiled hit header made
  have sized := declared_tags read compiled made tags
  have local_ := Typed.Internal.of_closed prep.closed _ (findDecl?_member prep.resolved).1
  obtain ⟨n,derived⟩ := Produced.forced_files lib compiled (original prep plain) prep.resolved local_
  have serial := Serial.image derived.image derived.typed sized ordinary
  have outcome := run_files (fuel:=fuel) (policy:=policy) compiled prep serial (params.valid.mp valid)
  cases seen : runHostObserved p d.name xs fuel policy with
  | error msg => rw [seen] at outcome; cases outcome; exact .inl rfl
  | ok pair =>
    obtain ⟨ans,regions⟩ := pair
    refine .inr ⟨ans,regions,rfl,(params.observed made).mp seen,?_⟩
    intro success
    have values := (report prep derived ordinary sized seen success).source params
    exact values.declared (CoreSyntax.Types.Intervals.fromFiles read hit) params.formals prep.signature

end ViveProofs.Execution.Domains
