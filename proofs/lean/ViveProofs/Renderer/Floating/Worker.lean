-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Worker
import ViveProofs.Renderer.Floating.Execution
import Vive.Core.Native.FloatingC

/-!
# VC-007 · Complete emitted floating worker definitions

`FloatingC.inspect` binds the original selected procedure to a
definition parsed from the prepared lowering's actual C translation
unit. The C parameter and local declarations specify the carrier
layout. The modeled invocation starts with corresponding parameter
bits and distinct writable storage for the physical objects.

`issued_refinement` gives a permitted Core execution matching the
C worker's status and all initialized numeric slots for any strict
IEEE platform. An arithmetic NaN is chosen before later operations
consume its stored representation. `issued_canonical` gives exact
agreement with the deterministic reference on the canonical platform.
Both results establish termination of the entire parsed definition.

The C model uses the header's bitcast and numerical primitive
contracts. Its observations are the returned status and scalar store.
The caller ABI, preprocessor, compiler and target execution form the
external boundary of the model.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core Native
open Vive.C.Floating (Platform runWorker)
open FloatingC (Issued)
open Arithmetic.Floating (Completion)
open Arithmetic.Floating.Sequence (Path Evaluation matches_entry)

abbrev Arguments (cert : Issued p l name) := Reference.FrameOccupancy.Composition.Inputs p.records cert.image.proc.decl

/-- From the modeled parameter objects, the emitted text returns
    with a store encoding the source's initialized numeric slots. -/
def Returns (cert : Issued p l name) (platform : Platform) (args : Reference.Slots) (ok : Bool)
    (out : Reference.Slots) : Prop :=
  let d := cert.image.definition
  let w := d.worker
  ∃ store, Objects w w.address store out ∧
    ∀ extra, runWorker d.text platform w.address (extra + cert.image.source.actions.length + 1) (initial w args) =
      .returned ok store

theorem issued_run (cert : Issued p l name) (contract : Contract platform choose) (inputs : Arguments cert args) :
    ∃ ok out, Evaluation choose cert.image.source.actions (Reference.entrySlots cert.image.proc args) ok out ∧
      Returns cert platform args ok out := by
  have init := Objects.enter (indexed cert.image.definition) cert.image.signature inputs
  obtain ⟨ok, out, store, result, matched, ran⟩ :=
    chain_run contract cert.image.chain cert.image.source.path (matches_entry inputs) init
  refine ⟨ok, out, result, store, matched, fun extra => ?_⟩
  rw [runWorker, cert.image.definition.parsed]
  exact ran extra

/-- Every modeled native return corresponds to a permissible chosen
    result in the reference graph, with identical observed slots. -/
theorem issued_refinement (cert : Issued p l name) (conforms : IEEEPlatform platform) (inputs : Arguments cert args) :
    ∃ ok out, Returns cert platform args ok out ∧
      Completion p policy oracle (Reference.Machine.frame cert.image.proc args) [] mem state (.returned ok out) mem state := by
  obtain ⟨ok, out, result, returns⟩ := issued_run cert conforms.contract inputs
  exact ⟨ok, out, returns, (Path.completion_iff cert.image.source.path).mpr ⟨ok, out, result, rfl, rfl, rfl⟩⟩

/-- With canonical NaNs, both interpreters agree on each live result
    and terminate within one step per instruction plus the return. -/
theorem issued_canonical (cert : Issued p l name) (inputs : Arguments cert args) :
    ∃ ok out, Returns cert canonical args ok out ∧
      ∀ extra, Reference.Machine.exec p policy (extra + cert.image.source.actions.length + 1)
        (Reference.Machine.frame cert.image.proc args) [] mem = .ok (.returned ok out, mem) := by
  obtain ⟨ok, out, result, returns⟩ := issued_run cert reference_contract inputs
  exact ⟨ok, out, returns, Path.exec cert.image.source.path result⟩

private theorem extend (w : Vive.C.Floating.Worker) (n k : Nat) (s : Vive.C.Scalar.Exit) :
    w.run platform addr (k + n) s =
      match w.run platform addr n s with
      | .running next => w.run platform addr k next
      | result => result := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [Nat.add_succ, Vive.C.Floating.Worker.run]
    cases w.step platform addr s <;> first | rfl | exact ih _

/-- No prefix reaches undefined behavior in the model. Every returned
    status and its physical store have a matching permitted execution. -/
theorem issued_status (cert : Issued p l name) (conforms : IEEEPlatform platform) (inputs : Arguments cert args)
    (fuel : Nat) :
    let d := cert.image.definition
    let w := d.worker
    match runWorker d.text platform w.address fuel (initial w args) with
    | .undefined => False
    | .running _ => True
    | .returned ok store => ∃ out, Objects w w.address store out ∧
        Completion p policy oracle (Reference.Machine.frame cert.image.proc args) [] mem state (.returned ok out) mem state := by
  obtain ⟨ok, out, ⟨store, objects, ran⟩, done⟩ :=
    issued_refinement (policy := policy) (oracle := oracle) (mem := mem) (state := state) cert conforms inputs
  have bounded := ran fuel
  simp only [runWorker, cert.image.definition.parsed] at bounded ⊢
  let cost := cert.image.source.actions.length + 1
  rw [show fuel + cert.image.source.actions.length + 1 = cost + fuel by dsimp [cost]; omega, extend] at bounded
  let w := cert.image.definition.worker
  cases r : Vive.C.Floating.Worker.run w platform w.address fuel ⟨w.entry, initial w args⟩ with
  | running => trivial
  | undefined => rw [r] at bounded; contradiction
  | returned =>
    rw [r] at bounded
    cases bounded
    exact ⟨out, objects, done⟩

structure FileCertificate (files : Vive.Source.Files) (name : String)
    (cert : Checked → Lowering → String → Type := Issued) where
  translation : ViveProofs.Surface.Translation files name
  lowering : Lowering
  prepared : Lowering.prepare translation.selected.graph name "" false = .ok lowering
  issued : cert translation.selected.graph lowering name

def certifyFileWith {cert : Checked → Lowering → String → Type}
    (inspect : ∀ graph lowering name, Result (cert graph lowering name)) (files : Vive.Source.Files) (name : String) :
    Result (FileCertificate files name cert) := do
  let tr ← ViveProofs.Surface.certify files name
  match prepared : Lowering.prepare tr.selected.graph name "" false with
  | .error why => throw why
  | .ok l => return ⟨tr, l, prepared, ← inspect tr.selected.graph l name⟩

def certifyFile (files : Vive.Source.Files) (name : String) : Result (FileCertificate files name) :=
  certifyFileWith FloatingC.inspect files name

end ViveProofs.Renderer.Floating
