-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Flow.Worker
import ViveProofs.Renderer.Optimization
import ViveProofs.Renderer.Floating.Flow.Inputs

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
open Renderer.Optimization (Observation Completed transfer)
open Vive.Compiler.Optimization (observed)
open Vive.C.Floating (Platform)
open Vive.C.Scalar (Store)
open Arithmetic.Floating (Prediction)

variable {c : Chain p l root}

abbrev Arguments (c : Chain p l root) := FrameOccupancy.Composition.Inputs p.records c.steps.original.decl

theorem Arguments.target (valid : Arguments c args) : Flow.Arguments c.steps.image args := by
  have entry : Flow.Inputs p.records c.steps.original.decl args := by
    refine ⟨valid,?_⟩
    intro i slot n hit _
    obtain ⟨_,decl,ty,_⟩ := counterpart c.parameters.symm hit
    have eq := congrArg (fun xs : List (Option Vive.C.Scalar.CType) => xs[i]?) c.steps.image.body.signature.1
    simp only [List.getElem?_map,decl,Option.map_some,ty] at eq
    obtain ⟨_,_,carrier⟩ := Option.map_eq_some.mp eq.symm
    rw [←ty]
    exact number_canonical carrier.symm
  exact entry.transfer c.steps.image.body.shape.1 c.parameters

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
