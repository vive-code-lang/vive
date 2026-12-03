-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Link
import Vive.Core.Reference.Provider.Environment
import Vive.Core.Reference.Typing.Control
import Vive.Core.Reference.Typing.Scalar
import Vive.Core.Reference.Typing.Resume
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

/-- The resources that cross the procedure boundary back to its caller. -/
noncomputable def publicAssets (d : Proc) (result : Option (Bool × Slots)) (a : Asset) : Nat :=
  match result with
  | none => 0
  | some (_, slots) => weight a.slot (slots.toList.take d.args.length)

/-- All resources of a returned frame are in the parameter slots. -/
theorem publicAssets_return {records : List Record} {d : Proc} {args slots : Slots} {ok : Bool}
    (returned : Outputs records d args ok slots) (a : Asset) :
    publicAssets d (some (ok, slots)) a = a.frame slots := by
  have locals : weight a.slot (slots.toList.drop d.args.length) = 0 := by
    apply weight.zero
    intro v hit
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem hit
    have bound : d.args.length + i < slots.size := by simp at inside; omega
    rw [List.getElem_drop, Array.getElem_toList, ← getElem!_pos slots _ bound]
    exact returned.free a (Nat.le_add_right ..)
  change _ = weight a.slot slots.toList
  conv => rhs; arg 2; rw [← List.take_append_drop d.args.length slots.toList]
  rw [weight.append, locals, Nat.add_zero]
  rfl

/-- A successful or refused call satisfies the corresponding declared exit,
including its loan origins. On a fault, there are no surviving result slots.
In each case the new releases and public frame account for every input and
freshly issued identity. The view `outcome` hides the text of fault messages. -/
structure Exit (records : List Record) (d : Proc) (args : Slots) (m : Memory)
    (result : Option (Bool × Slots)) (n : Memory) : Prop where
  outputs : ∀ ok slots, result = some (ok, slots) → Outputs records d args ok slots
  ledger : Ledger (fun a => a.frame args) m (publicAssets d result) n

/-- The disposal check recognizes each declared parameter layout as non-owning.
It checks scalars and views directly and descends into product and variant fields. -/
abbrev NonOwning (records : List Record) (d : Proc) : Prop :=
  d.args.all (fun s => Ownership.disposable records (.data (FrameOccupancy.Composition.layout records s.ty))) = true

open FrameOccupancy.Composition in
private theorem NonOwning.parameters {records : List Record} {d : Proc} {slots : Slots}
    (signature : NonOwning records d) (live : Slot → Bool)
    (present : ∀ (i : Nat) s, d.args[i]? = some s → slots[i]?.join.isSome = live s)
    (stored : ∀ (i : Nat) s, d.args[i]? = some s → live s = true →
      ∃ v, slots[i]! = some v ∧ Shaped records (layout records s.ty) v) (a : Asset) :
    weight a.slot (slots.toList.take d.args.length) = 0 := by
  apply weight.zero
  intro val hit
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem hit
  obtain ⟨formal, bound⟩ : i < d.args.length ∧ i < slots.size := by
    simp at inside
    omega
  have found := getElem?_pos d.args i formal
  rw [List.getElem_take, Array.getElem_toList, ← getElem!_pos slots i bound]
  refine Ownership.omitted (args := slots) (fact := .possible (layout records d.args[i].ty)) a ?_
    (List.all_eq_true.mp signature _ (List.getElem_mem formal))
  intro v occupied
  have active : live d.args[i] = true := by
    rw [← present i _ found, ← CallInventory.value_eq_join, occupied]
    rfl
  obtain ⟨_, cell, shaped⟩ := stored i _ found active
  cases Option.some.inj (cell.symm.trans occupied)
  exact shaped

/-- With a non-owning signature, a completed success, refusal or fault
returns the initial capacity and adds exactly one receipt for every ID
the call allocated. The permutation allows disposal in any order. -/
theorem Exit.releases {records : List Record} {d : Proc} (done : Exit records d args m result n)
    (inputs : Inputs records d args) (signature : NonOwning records d) :
    (newReleases m n).Perm (List.range' m.owners (n.owners - m.owners)) ∧
    newHandleReleases m n = [] ∧ n.held = m.held := by
  have entered : (fun a : Asset => a.frame args) = (fun _ => 0) := by
    funext a
    have init := signature.parameters Slot.live inputs.present inputs.stored a
    simpa [Asset.frame, ← inputs.arity] using init
  have returned : publicAssets d result = (fun _ => 0) := by
    cases result with
    | none => rfl
    | some r =>
      obtain ⟨ok, slots⟩ := r
      have observed := done.outputs ok slots rfl
      funext a
      exact signature.parameters (d.liveOnExit ok) observed.returned.present
        (fun _ _ found live => observed.stored found live) a
  have kept := done.ledger
  rw [entered, returned] at kept
  exact kept.empty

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
