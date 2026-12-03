-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link
import Vive.Core.Reference.Provider.Environment
import ViveProofs.Execution.Accounting
import ViveProofs.Execution.Dispatch
import ViveProofs.Execution.Ledger
import ViveProofs.Execution.Frames

/-!
# Core execution (VC-002 through VC-005, VC-007)

The reference machine keeps locals and formal parameters in one array.
A caller gets only the formal parameters. This specification counts ownership
in those public slots on either ordinary exit. A fault unwinds every frame.
An owner can be nested in a record, buffer or sparse cell.
-/

namespace ViveProofs.Execution

open Vive.Core Reference
open Vive.Compiler
open Vive.Compiler.Correspondence.Link (outcome)
open FrameOccupancy.Composition (Certificate Inputs Outputs)
open Ownership (Asset Balance Appends remaining)
open Machine (frame)

/-- All resources of a returned frame are in the parameter slots. -/
theorem publicAssets_return {records : List Record} {d : Proc} {args slots : Slots} {ok : Bool}
    (returned : Outputs records d args ok slots) (a : Asset) :
    publicAssets d (some (ok, slots)) a = a.frame slots :=
  publicAssets_of_publicOnly (fun a _ past => returned.free a past) a

/-- A successful or refused call satisfies the corresponding declared exit,
including its loan origins. On a fault, there are no surviving result slots.
In each case the new releases and public frame account for every input and
freshly issued identity. The view `outcome` hides the text of fault messages. -/
structure Exit (records : List Record) (d : Proc) (args : Slots) (m : Memory)
    (result : Option (Bool × Slots)) (n : Memory) : Prop where
  outputs : ∀ ok slots, result = some (ok, slots) → Outputs records d args ok slots
  ledger : Ledger (fun a => a.frame args) m (publicAssets d result) n

theorem Exit.typed (h : Exit rs d args m result n) : TypedExit rs d args m result n := by
  refine ⟨?_,h.ledger⟩
  intro ok slots done
  have out := h.outputs ok slots done
  exact ⟨Typed.output_parameters out,fun a _ past => out.free a past⟩

/-- With a non-owning signature, a completed success, refusal or fault
returns the initial capacity and adds exactly one receipt for every ID
the call allocated. The permutation allows disposal in any order. -/
theorem Exit.releases {records : List Record} {d : Proc} (done : Exit records d args m result n)
    (inputs : Inputs records d args) (signature : NonOwning records d) :
    (newReleases m n).Perm (List.range' m.owners (n.owners - m.owners)) ∧
    newHandleReleases m n = [] ∧ n.held = m.held :=
  done.typed.releases inputs signature

private theorem finish {result : Machine.Stop}
    (balance : Balance (fun a => a.frame args) m (remaining (.stop result n)) n)
    (logs : Appends m n)
    (returns : ∀ ok slots, result = .returned ok slots → Outputs records d args ok slots) :
    Exit records d args m (outcome result) n := by
  have all := ledger balance logs
  cases result with
  | fault msg => exact ⟨(fun _ _ eq => by cases eq), all⟩
  | returned ok slots =>
    have out := returns ok slots rfl
    refine ⟨(fun _ _ eq => by cases eq; exact out), ?_⟩
    rw [outcome, funext (publicAssets_return out)]
    exact all

/-- On any finite prefix, each frame's loan facts refer to the arguments of
that invocation. The active frame, suspended callers and new release receipts
account for all incoming and newly issued resources. -/
theorem serialPrefix (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some proc) (inputs : Inputs p.records proc.decl args)
    (funds : Asset.capacity.frame args ≤ m.held)
    (host : Ownership.Accounted p oracle) (durable : Ownership.Durable oracle)
    (run : Provider.Prefix p policy oracle proc args m start f stack n last) :
    Frames source p policy proc args f stack ∧ Ledger (fun a => a.frame args) m (Ownership.assets f stack) n := by
  obtain ⟨balance, logs⟩ := cert.lifetime resolved inputs funds host durable run
  exact ⟨frames cert resolved inputs (run.current host.1), ledger balance logs⟩

/-- Every completed serial execution using the given provider relation.
The host supplies correctly typed replies, accounts for transferred resources
and retains earlier release receipts. -/
theorem provider (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some proc) (inputs : Inputs p.records proc.decl args)
    (funds : Asset.capacity.frame args ≤ m.held)
    (host : Ownership.Accounted p oracle) (durable : Ownership.Durable oracle)
    (run : Provider.Execution p policy oracle (frame proc args) [] m start stop n last) :
    Exit p.records proc.decl args m (outcome stop) n := by
  have entered : Ownership.assets (frame proc args) [] = fun a => a.frame args :=
    funext fun a => a.entry proc args
  have kept := cert.execute resolved inputs ⟨_, .root, .entry⟩ (by rw [entered]; exact funds) host run
  rw [entered] at kept
  refine finish kept (Ownership.records durable run) ?_
  intro ok slots eq
  subst stop
  exact Provider.responds cert resolved host.1 _ _ _ _ _ _ _ inputs run

/-- The contract can be transported through a translation preserving completed
observations, even if fault locations and instruction counts differ. -/
theorem observed (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some proc) (inputs : Inputs p.records proc.decl args)
    (funds : Asset.capacity.frame args ≤ m.held)
    (host : Ownership.Accounted p oracle) (durable : Ownership.Durable oracle)
    (run : ∃ stop, Provider.Execution p policy oracle (frame proc args) [] m start stop n last ∧
      outcome stop = result) :
    Exit p.records proc.decl args m result n := by
  obtain ⟨stop, ran, rfl⟩ := run
  exact provider cert resolved inputs funds host durable ran

/-- The executable serial machine has no external-provider obligations. -/
theorem serial (cert : Certificate source p name hosted)
    (resolved : p.findProc? name = some proc) (inputs : Inputs p.records proc.decl args)
    (funds : Asset.capacity.frame args ≤ m.held)
    (run : Machine.exec p policy fuel (frame proc args) [] m = .ok (stop, n)) :
    Exit p.records proc.decl args m (outcome stop) n :=
  provider cert resolved inputs funds Ownership.Accounted.closed Ownership.durable_closed
    (Provider.Execution.of_exec (host := ()) run)

/-- Read only the certificate needed by the runner that will execute the graph.
`checks` is the compiler's entry coverage result. -/
def Covers (checks : ProofReport.EntryChecks p name) : Prop :=
  if p.procs.any Capabilities.usesSchedule then ∃ cert, checks.tree = some (.ok cert)
  else (∃ cert, checks.frame = .ok cert) ∨ (∃ cert, checks.hosted = some (.ok cert))

/-- The common entry point used for both serial and scheduled execution. Its
own dispatch and the compiler coverage result select the appropriate proof.
The theorem is conditional on a completed execution, including a reported fault. -/
theorem callable (checks : ProofReport.EntryChecks p name) (covers : Covers checks)
    (resolved : p.findProc? name = some proc) (inputs : Inputs p.records proc.decl args)
    (funds : Asset.capacity.frame args ≤ m.held)
    (run : Scheduler.callable p proc args policy fuel m = .ok (stop, n)) :
    Exit p.records proc.decl args m (outcome stop) n := by
  by_cases workers : p.procs.any Capabilities.usesSchedule = true
  · simp only [Covers, workers, if_true] at covers
    obtain ⟨cert, _⟩ := covers
    simp only [Scheduler.callable, workers, Bool.not_true, Bool.false_eq_true, ↓reduceIte, pure_bind] at run
    obtain ⟨_, _, run⟩ := Result.bind_ok run
    obtain ⟨out, ran, eq⟩ := Result.bind_ok run
    cases eq
    obtain ⟨kept, logs, returns⟩ := scheduled cert resolved inputs funds ran
    exact finish kept logs returns
  · simp only [Covers, workers, if_false] at covers
    have ran : Machine.exec p policy fuel (frame proc args) [] m = .ok (stop, n) := by
      simpa [Scheduler.callable, workers] using run
    rcases covers with ⟨cert, _⟩ | ⟨cert, _⟩ <;> exact serial cert resolved inputs funds ran

end ViveProofs.Execution
