-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Execution.Domains.Execution
import ViveProofs.Execution.Domains.Reports
import ViveProofs.HostEntry.Lexical

/-! Mathematical integer and Boolean postconditions for the actual public host report, expressed in the original linked declaration. -/
namespace ViveProofs.Execution.Domains
open Vive.Core Reference Typing
open ViveProofs.Arithmetic (Representable InRange range_of_contains)

open ViveProofs.HostEntry

private theorem publish (status : Status d stop ok xs msg)
    (done : ∀ slots, stop = .returned true slots → Values d.args.toArray slots) (success : ok = true) :
    Results d xs := by
  cases status with
  | success outputs => exact (done _ rfl).outputs outputs
  | refusal | fault => contradiction

theorem report (proc : Prepared p name g q) (produced : Produced g name n) (ordinary : Typed.Unscheduled g)
    (code_ : AtSites g name n) (seen : runHostObserved p name xs fuel policy = .ok (out,regions)) (success : out.ok) :
    Results q.decl out.outputs := by
  obtain ⟨args,m,stop,final,initial,ran,reported⟩ := proc.invokes.mp seen
  obtain ⟨size,valid⟩ := bound initial
  apply publish reported.status _ success
  rintro slots rfl
  unfold Typed.Unscheduled at ordinary
  have raw : Machine.exec g policy fuel (Machine.frame q args) [] m = .ok (.returned true slots,final) := by
    simpa [Scheduler.callable,ordinary] using ran
  exact returned produced.typed produced.dispatch produced.instantiated code_ (Provider.closed_supplies g Reply)
    proc.resolved size valid (Provider.Execution.of_exec (host:=()) raw)

/-- For any actual successful report, each declared result appears
    at its own position with the declared name. Integer words encode
    values in their declared intervals, and Boolean words are bits. -/
theorem lexical (lib : Specialization.Library) (read : Vive.Frontend.fromFiles files = .ok source)
    (compiled : Vive.Compiler.fromFiles files = .ok p) (hit : d ∈ source.program.procs) (header : KeyLower.Ports.Entry d)
    (made : prepareHostEntry p d.name = .ok e) (fragment : ViveProofs.Typing.Producer.Fragment e.program)
    (ordinary : Typed.Unscheduled e.program) (code_ : Program e.program)
    (seen : runHostObserved p d.name xs fuel policy = .ok (out,regions)) (success : out.ok) : Results d out.outputs := by
  have prep := Prepared.checked made
  obtain ⟨n,derived⟩ := prep.fromFiles lib compiled fragment ordinary
  exact (report prep derived ordinary (code_.sites derived.typed) seen success).source (lexical_parameters read compiled hit header made)

end ViveProofs.Execution.Domains
