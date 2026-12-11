-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Floating.Worker
import ViveProofs.Renderer.Floating.Primitives.Agreement

/-!
# Numerical assumptions for a single emitted worker

`requested` proves that each successful evaluation request has the
primitive and precisions read from the calculation. If platforms agree
on the primitives in a definition, every finite prefix has the same
status and physical store on both. This yields an all-input refinement
theorem assuming IEEE results only for those primitives. In particular,
`issued_bits` establishes deterministic reference agreement for any
platform when a definition performs only integer steps on encodings.
-/

namespace ViveProofs.Renderer.Floating

open Vive.Core
open Native.FloatingC (Issued)
open Vive.C.Floating
open Arithmetic.Floating (Completion)

theorem same_returns {cert : Issued p l name} (h : Agrees cert.image.definition.worker a b)
    (ran : Returns cert a args ok out) : Returns cert b args ok out := by
  obtain ⟨store, objects, exec⟩ := ran
  refine ⟨store, objects, fun extra => ?_⟩
  specialize exec extra
  simp only [runWorker, cert.image.definition.parsed] at exec ⊢
  rw [← same_run h]
  exact exec

/-- The numerical target assumptions involve only operations occurring
    in the body of the selected C worker, with their exact precisions. -/
theorem issued_required (cert : Issued p l name) (h : Requires cert.image.definition.worker host)
    (inputs : Arguments cert args) :
    ∃ ok out, Returns cert host args ok out ∧
      Completion p policy oracle (Reference.Machine.frame cert.image.proc args) [] mem state (.returned ok out) mem state := by
  obtain ⟨_, valid, same⟩ := h.extension
  obtain ⟨ok, out, ran, source⟩ := issued_refinement cert valid inputs
  exact ⟨ok, out, same_returns same ran, source⟩

/-- A worker with an empty primitive list is independent of the
    numerical platform and implements the deterministic Core machine. -/
theorem issued_bits (cert : Issued p l name) (raw : Worker.primitives cert.image.definition.worker = [])
    (host : Platform) (inputs : Arguments cert args) :
    ∃ ok out, Returns cert host args ok out ∧
      ∀ extra, Reference.Machine.exec p policy (extra + cert.image.source.actions.length + 1)
        (Reference.Machine.frame cert.image.proc args) [] mem = .ok (.returned ok out, mem) := by
  obtain ⟨ok, out, ran, source⟩ := issued_canonical cert inputs
  exact ⟨ok, out, same_returns (.of_empty raw _ _) ran, source⟩

theorem required_status (cert : Issued p l name) (conforms : Requires cert.image.definition.worker platform) (inputs : Arguments cert args)
    (fuel : Nat) :
    let d := cert.image.definition
    let w := d.worker
    match runWorker d.text platform w.address fuel (initial w args) with
    | .undefined => False
    | .running _ => True
    | .returned ok store => ∃ out, Objects w w.address store out ∧
        Completion p policy oracle (Reference.Machine.frame cert.image.proc args) [] mem state (.returned ok out) mem state := by
  obtain ⟨_, valid, same⟩ := conforms.extension
  have status := issued_status (policy := policy) (oracle := oracle) (mem := mem) (state := state)
    cert valid inputs fuel
  simp only [runWorker, cert.image.definition.parsed] at status ⊢
  rw [same_run same] at status
  exact status

end ViveProofs.Renderer.Floating
