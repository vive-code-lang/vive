-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Worker
import ViveProofs.Renderer.Optimization
import Vive.Compiler.RenderedFloating

/-!
# VC-007 · Complete observations through optimization and C rendering

The chain relates the original selected procedure to its optimized
Core procedure and then to the parsed C definition. A matching public
signature transports the physical input tuple to the intermediate.
The C result contract has a unique result for each listed primitive.
Completed executions in both directions preserve status, public
parameter slots and memory. Private local slots follow the optimized
graph. A forward intermediate also supplies an all-input termination
bound for the native worker and termination of the source.
-/

namespace ViveProofs.Renderer.Floating.Flow

namespace Optimized

open Vive.Core Reference
open Vive.Compiler.RenderedFloating (Chain SameParameters key)
open FrameOccupancy.Composition (Inputs Shaped layout)
open Native.FloatingC.Workers (storage Signature)
open Renderer.Optimization (Observation Completed transfer)
open Vive.Compiler.Optimization (observed)
open Vive.C.Floating (Platform)
open Vive.C.Scalar (Store)
open Arithmetic.Floating (Prediction)

variable {c : Chain p l root}

abbrev Arguments (c : Chain p l root) := FrameOccupancy.Composition.Inputs p.records c.steps.original.decl

private theorem param {i : Nat} {a b : Proc} (same : SameParameters a b) (declared : b.args[i]? = some v) :
    ∃ u, a.args[i]? = some u ∧ u.ty = v.ty ∧ u.live = v.live := by
  have lookup := congrArg (fun xs : List (Ty × Bool) => xs[i]?) same
  simp only [List.getElem?_map, declared, Option.map_some] at lookup
  obtain ⟨_, found, eq⟩ := Option.map_eq_some.mp lookup
  exact ⟨_, found, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

private theorem parameter_storage {i : Nat} (sig : Signature q worker) (slot : q.decl.args[i]? = some v) :
    ∃ ty, storage v.ty = some ty := by
  have eq := congrArg (fun xs : List (Option Vive.C.Scalar.CType) => xs[i]?) sig.1
  simp only [List.getElem?_map, slot, Option.map_some] at eq
  obtain ⟨_, _, t⟩ := Option.map_eq_some.mp eq.symm
  exact ⟨_, t.symm⟩

private theorem transport (ok : storage ty = some t) (value : Shaped rs (layout rs ty) v) :
    Shaped ts (layout ts ty) v := by
  cases ty <;> try contradiction
  all_goals cases value; constructor

theorem Arguments.target (valid : Arguments c args) : Flow.Arguments c.steps.image args := by
  have same := c.parameters
  have arity := congrArg List.length same
  simp only [List.length_map] at arity
  refine ⟨valid.arity.trans arity, ?_, ?_, ?_⟩
  · intro i a hit
    obtain ⟨_, before, _, occupied⟩ := param same hit
    exact (valid.present _ _ before).trans occupied
  · intro i a hit present bytes
    obtain ⟨_, before, typed, occupied⟩ := param same hit
    exact valid.views _ _ before (occupied.trans present) (typed ▸ bytes)
  · intro i a hit present
    obtain ⟨_, before, typed, occupied⟩ := param same hit
    obtain ⟨v, seen, shaped⟩ := valid.stored _ _ before (occupied.trans present)
    rw [typed] at shaped
    obtain ⟨_, kind⟩ := parameter_storage c.steps.image.body.signature hit
    exact ⟨v, seen, transport kind shaped⟩

theorem observation {i : Nat} (inside : i < count)
    (same : observed count (.returned a s) = observed count (.returned b t)) : a = b ∧ s[i]! = t[i]! := by
  obtain ⟨ok, slots⟩ := Prod.mk.inj (Option.some.inj same)
  have eq := congrArg (fun xs : List (Option Value) => xs[i]?) slots
  have hit : (List.range count)[i]? = some i := by simp [inside]
  simp only [List.getElem?_map, hit, Option.map_some, Option.some.injEq] at eq
  exact ⟨ok, Option.some.inj eq⟩

def View (c : Chain p l root) (result : Observation) (ok : Bool) (store : Store) : Prop :=
  let worker := c.steps.image
  ∃ pc slots, Here worker pc slots store ∧ observed worker.proc.decl.args.length (.returned ok slots) = result

abbrev Target (c : Chain p l root) (host : Platform) := Requires c.steps.image.worker host

theorem paired (c : Chain p l root) (valid : Arguments c args) (host : Target c platform) (fuel : Nat) :
    Paired c.steps.image policy m platform Prediction.reference args fuel :=
  issued_unique c.steps.image c.unique valid.target host fuel

theorem source_to_native {result : Observation} (c : Chain p l root) (valid : Arguments c args) (host : Target c platform)
    (ran : Completed p c.steps.original policy args m result final) :
    final = m ∧ ∃ fuel ok store, observe c.steps.image platform args fuel = .returned ok store ∧
      View c result ok store := by
  obtain ⟨fuel, _, run, seen⟩ := (transfer c.steps c.steps.image.selected valid).mp ran
  obtain ⟨ok, out, pc, store, eq, mem, found, here, _⟩ := (paired c valid host fuel).of_stop run
  rw [eq] at seen
  exact ⟨mem, fuel, ok, store, found, pc, out, here, seen⟩

theorem native_to_source (c : Chain p l root) (valid : Arguments c args) (host : Target c platform)
    (ran : observe c.steps.image platform args fuel = .returned ok store) :
    ∃ result, Completed p c.steps.original policy args m result m ∧ View c result ok store := by
  have path := paired (policy := policy) (m := m) c valid host fuel
  obtain ⟨pc, out, here, _, _, exact⟩ := path.of_native (oracle := Provider.closed) (state := ()) ran
  have returned := exact (fun _ _ h => h)
  exact ⟨_, (transfer c.steps c.steps.image.selected valid).mpr ⟨fuel, _, returned, rfl⟩, pc, out, here, rfl⟩

/-- For a forward target graph, the physical input tuple suffices
    to obtain both a source return and a matching native observation. -/
theorem terminates (c : Chain p l root) (valid : Arguments c args) (host : Target c platform)
    (forward : c.steps.image.Forward) (enough : c.steps.image.proc.code.size ≤ fuel) :
    ∃ ok store result, observe c.steps.image platform args fuel = .returned ok store ∧
      Completed p c.steps.original policy args m result m ∧ View c result ok store := by
  obtain ⟨ok, store, ran⟩ := (paired (policy := policy) (m := m) c valid host fuel).terminates forward enough
  obtain ⟨result, source, view⟩ := native_to_source c valid host ran
  exact ⟨ok, store, result, ran, source, view⟩

abbrev FileCertificate (files : Vive.Source.Files) (name : String) := Floating.FileCertificate files name Chain

def certifyFile (files : Vive.Source.Files) (name : String) : Result (FileCertificate files name) :=
  certifyFileWith Vive.Compiler.RenderedFloating.inspect files name

end Optimized

end ViveProofs.Renderer.Floating.Flow
