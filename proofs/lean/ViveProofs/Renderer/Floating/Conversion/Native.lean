-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Conversion.Path
import ViveProofs.Arithmetic.Conversion.Input
import ViveProofs.Renderer.Floating.Flow.Optimized

/-!
# Certifying a numerical postcondition through the rendered worker

The certificate binds a mathematical decision tree to the original
selected procedure and a proof from that procedure to the actual
emitted C definition via the optimizer. The unary conversion's
result index lies in the public projection preserved by optimization.

`correct` gives terminating source and native executions with the
requested status and result. `Correct.bits` identifies the C object
that contains the output encoding on success, with its physical type
and stored integer value.
-/

namespace ViveProofs.Renderer.Floating.Conversion

open Vive.Core Reference
open Vive.Compiler.Correspondence.Conversion
open Arithmetic.Conversion
open Vive.Compiler.RenderedFloating (Chain)
open Vive.Compiler.Optimization (observed)
open ViveProofs.Renderer.Floating.Flow (observe Here)
open ViveProofs.Renderer.Floating.Flow.Optimized (source_to_native Target)
open Vive.C.Floating (Platform)

structure Certificate (files : Vive.Source.Files) (name : String) (spec : Schema) where
  worker : Renderer.Floating.Flow.Optimized.FileCertificate files name
  computes : Implements worker.issued.steps.original spec

def certify (files : Vive.Source.Files) (name : String) (spec : Schema) : Result (Certificate files name spec) := do
  let worker ← Renderer.Floating.Flow.Optimized.certifyFile files name
  let some proof := spec.check? worker.issued.steps.original
    | throw s!"'{name}' has a different interface or public conversion formula"
  return ⟨worker, proof.down⟩

abbrev Certificate.compiled (cert : Certificate files name spec) := cert.worker.issued

private theorem observation {i : Nat} (inside : i < count)
    (same : observed count (.returned a s) = observed count (.returned b t)) : a = b ∧ s[i]! = t[i]! := by
  obtain ⟨ok, slots⟩ := Prod.mk.inj (Option.some.inj same)
  have eq := congrArg (fun xs : List (Option Value) => xs[i]?) slots
  have hit : (List.range count)[i]? = some i := by simp [inside]
  simp only [List.getElem?_map, hit, Option.map_some, Option.some.injEq] at eq
  exact ⟨ok, Option.some.inj eq⟩

/-- Corresponding source and C observations at a public conversion's
    result slot. Both executions terminate and agree on refusal. -/
def Correct (c : Chain p l name) (policy : RunPolicy) (m : Memory) (host : Platform) (args : Slots)
    (expected : Option Value) (out : Nat := 1) :=
  let source := c.steps.original
  let target := c.steps.image
  ∃ src fuel pc slots store,
    Machine.exec p policy source.code.size (Machine.frame source args) [] m = .ok (.returned expected.isSome src, m) ∧
    Publishes out expected expected.isSome src ∧
    observe target host args fuel = .returned expected.isSome store ∧
    Here target pc slots store ∧ Publishes out expected expected.isSome slots

theorem correct {form : Schema out} (c : Chain p l name) (spec : Implements c.steps.original form)
    (supplied : FrameOccupancy.Composition.Inputs p.records c.steps.original.decl args) (target : Target c host) :
    Correct c policy m host args (form.tree.eval (inputs args)) out := by
  obtain ⟨ok, s, ran, published⟩ := computes (policy := policy) (m := m) (extra := 0) spec.program supplied
  rw [Nat.zero_add] at ran
  obtain ⟨_, fuel, status, store, native, pc, slots, here, view⟩ :=
    source_to_native c supplied target ⟨_, _, ran, rfl⟩
  have sig := congrArg List.length c.parameters
  simp only [List.length_map] at sig
  rw [← sig] at view
  have inside : out < c.steps.original.decl.args.length := by simp [arity spec.interface]
  obtain ⟨rfl, eq⟩ := observation inside view
  refine ⟨s, fuel, pc, slots, store, ?_⟩
  rw [← published.1]
  exact ⟨ran, published, native, here, published.1, fun returned => eq.trans (published.2 returned)⟩

/-- Physical contents of the public output object in the C store. -/
theorem Correct.bits {c : Chain p l name} (ran : Correct c policy m host args (some v) out)
    (numeric : representation v = some n) :
    let target := c.steps.image
    ∃ fuel store place cell,
      observe target host args fuel = .returned true store ∧
      (Native.FloatingC.Workers.layout target.worker).place out = some place ∧
      store (target.worker.address place) = some cell ∧ cell.ty = n.ty ∧ cell.contents = some n.val := by
  obtain ⟨_, fuel, _, _, store, _, _, native, here, pub⟩ := ran
  have val := pub.2 rfl
  rw [CallInventory.value_eq_join] at val
  obtain ⟨place, cell, writes⟩ := here.objects.values out v n (Option.join_eq_some.mp val) numeric
  exact ⟨fuel, store, place, cell, native, writes⟩

private theorem read (pub : Publishes i r ok s) : (if ok then s[i]! else none) = r := by
  cases r with
  | none => simp [pub.1]
  | some v => simp [pub.1, pub.2 pub.1]

theorem Correct.unique {c : Chain p l name} (a : Correct c policy m host args x) (b : Correct c policy m host args y) :
    x = y := by
  obtain ⟨s, _, _, _, _, left, pub, _⟩ := a
  obtain ⟨t, _, _, _, _, right, second, _⟩ := b
  have same := (Prod.mk.inj (Except.ok.inj (left.symm.trans right))).1
  obtain ⟨ok, slots⟩ := Machine.Stop.returned.inj same
  calc
    x = if x.isSome then s[1]! else none := (read pub).symm
    _ = if y.isSome then t[1]! else none := by rw [ok, slots]
    _ = y := read second

end ViveProofs.Renderer.Floating.Conversion
