-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Typing.Ownership.Accounting
import ViveProofs.Execution.Image
import ViveProofs.Execution.Ledger

/-! The observed owner, handle and capacity ledger follows from type
    preservation and structural permissions on the selected graph. -/
namespace ViveProofs.Execution
open Vive.Core Reference
open Vive.Compiler.Correspondence.Link (outcome)
open FrameOccupancy.Composition (Inputs)
open Ownership (Asset)
open Typed.Accounting (Pays)

/-- The resources that cross the procedure boundary back to its caller. -/
noncomputable def publicAssets (d : Proc) (result : Option (Bool × Slots)) (a : Asset) : Nat :=
  match result with
  | none => 0
  | some (_, slots) => weight a.slot (slots.toList.take d.args.length)

/-- All resources of a returned frame are in the parameter slots. -/
theorem publicAssets_of_publicOnly {d : Proc} {slots : Slots} {ok : Bool}
    (returned : Typed.PublicOnly d slots) (a : Asset) :
    publicAssets d (some (ok, slots)) a = a.frame slots := by
  have locals : weight a.slot (slots.toList.drop d.args.length) = 0 := by
    apply weight.zero
    intro v hit
    obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem hit
    have bound : d.args.length + i < slots.size := by simp at inside; omega
    rw [List.getElem_drop, Array.getElem_toList, ← getElem!_pos slots _ bound]
    exact returned a _ (Nat.le_add_right ..)
  change _ = weight a.slot slots.toList
  conv => rhs; arg 2; rw [← List.take_append_drop d.args.length slots.toList]
  rw [weight.append, locals, Nat.add_zero]
  rfl

/-- A return exposes its live formals, accounts for every owner, and
    leaves the private slots resource-free. Faults unwind all frames. -/
structure TypedExit (records : List Record) (d : Proc) (args : Slots) (m : Memory)
    (result : Option (Bool × Slots)) (n : Memory) : Prop where
  returns : ∀ ok slots, result = some (ok,slots) → Typed.Parameters records d (d.liveOnExit ok) slots ∧ Typed.PublicOnly d slots
  ledger : Ledger (fun a => a.frame args) m (publicAssets d result) n

/-- The disposal check recognizes each declared parameter layout as non-owning.
It checks scalars and views directly and descends into product and variant fields. -/
abbrev NonOwning (records : List Record) (d : Proc) : Prop :=
  d.args.all (fun s => Ownership.disposable records (.data (FrameOccupancy.Composition.layout records s.ty))) = true

open FrameOccupancy.Composition in
private theorem NonOwning.parameters {records : List Record} {d : Proc} {slots : Slots}
    (signature : NonOwning records d) (typed : Typed.Parameters records d live slots) (a : Asset) :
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
  exact (typed _ _ found).typed

/-- With a non-owning signature, a completed success, refusal or fault
returns the initial capacity and adds exactly one receipt for every ID
the call allocated. The permutation allows disposal in any order. -/
theorem TypedExit.releases {records : List Record} {d : Proc} (done : TypedExit records d args m result n)
    (inputs : Inputs records d args) (signature : NonOwning records d) :
    (newReleases m n).Perm (List.range' m.owners (n.owners - m.owners)) ∧
    newHandleReleases m n = [] ∧ n.held = m.held := by
  have entered : (fun a : Asset => a.frame args) = (fun _ => 0) := by
    funext a
    have init := signature.parameters (Typed.input_parameters inputs) a
    simpa [Asset.frame, ← inputs.arity] using init
  have returned : publicAssets d result = (fun _ => 0) := by
    cases result with
    | none => rfl
    | some r =>
      obtain ⟨ok, slots⟩ := r
      have observed := done.returns ok slots rfl
      funext a
      exact signature.parameters observed.1 a
  have kept := done.ledger
  rw [entered, returned] at kept
  exact kept.empty

theorem Image.accounting (h : Image p root) (typed : Typing.WellTyped p root n) (tags : Typed.WordTags p.records)
    (ordinary : Typed.Accounting.NoPools p root n) : Typed.Accounting.Program p root n :=
  ⟨typed, h.dispatch typed, (h.code.executable typed).instantiated, h.records, tags, ordinary⟩

theorem typedPrefix (law : Typed.Accounting.Program p name notes) (lookup : p.findProc? name = some q)
    (mono : q.decl.params = []) (input : Inputs p.records q.decl args) (funds : Asset.capacity.frame args ≤ m.held)
    (hosted : Pays p oracle) (run : Provider.Prefix p policy oracle q args m host f stack mem state) :
    Ledger (fun a => a.frame args) m (Ownership.assets f stack) mem := by
  obtain ⟨balance,logs⟩ := law.prefix_ hosted lookup mono input funds run
  exact ledger balance logs

theorem typedProvider (law : Typed.Accounting.Program p name notes) (lookup : p.findProc? name = some q)
    (mono : q.decl.params = []) (input : Inputs p.records q.decl args) (funds : Asset.capacity.frame args ≤ m.held)
    (hosted : Pays p oracle) (run : Provider.Execution p policy oracle (Machine.frame q args) [] m host stop mem state) :
    TypedExit p.records q.decl args m (outcome stop) mem := by
  obtain ⟨returns,balance,logs⟩ := law.execution hosted lookup mono input funds run
  have kept := ledger balance logs
  cases stop with
  | fault => exact ⟨(fun _ _ eq => by cases eq),kept⟩
  | returned ok slots =>
    refine ⟨(fun _ _ eq => by cases eq; exact returns),?_⟩
    rw [outcome, funext (publicAssets_of_publicOnly returns.2)]
    exact kept

theorem typedCallable (law : Typed.Accounting.Program p name notes) (lookup : p.findProc? name = some q)
    (mono : q.decl.params = []) (input : Inputs p.records q.decl args) (funds : Asset.capacity.frame args ≤ m.held)
    (ordinary : Typed.Unscheduled p) (run : Scheduler.callable p q args policy fuel m = .ok (stop,mem)) :
    TypedExit p.records q.decl args m (outcome stop) mem := by
  unfold Typed.Unscheduled at ordinary
  have done : Machine.exec p policy fuel (Machine.frame q args) [] m = .ok (stop,mem) := by
    simpa [Scheduler.callable,ordinary] using run
  exact typedProvider law lookup mono input funds .closed (Provider.Execution.of_exec (host := ()) done)

end ViveProofs.Execution
