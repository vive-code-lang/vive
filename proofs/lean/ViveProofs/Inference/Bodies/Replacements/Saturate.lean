-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Settle

/-! When the last pending body has been processed, the
    trial's value anchors are reflected in the returned
    forest. A value forced by all full models is reported. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Snapshot finishScan observedType)
open Discovery.Replacement (finishScan_iff observed_iff)

def Saturated (q : Data) :=
  ∀ i ty, PrivateInputs.valueAnchor q.types ty → (∀ τ, Satisfied q τ → τ i = ty) → observedType q.forest i = some ty

theorem complete_round {q : Snapshot old} (h : Input allowed q) (m : Satisfied q σ)
    (last : (finishScan q).pending.queue.todo = []) : Saturated (finishScan q) := by
  have p := (batch h m).progress
  have done : q.pending.queue.todo = [] := by
    cases eq : q.pending.queue.todo with
    | nil => rfl
    | cons x xs =>
      have hit := p.todo (show x ∈ q.pending.queue.todo by simp [eq])
      simp [last] at hit
  intro i ty value full
  rw [p.env] at value
  rw [finishScan_iff _ done h.bounds h.edges.all ⟨σ,(satisfied_iff ..).mp m⟩]
  refine .inr ⟨value,?_⟩
  exact fun τ fit => full τ (batch h ((satisfied_iff ..).mpr fit)).satisfies

theorem no_edges {q : Data} (empty_ : q.deferred = {}) (m : Discovery.fits q σ) : Satisfied q σ := by
  refine ⟨m,?_⟩
  intro i x mem
  simp [edges,empty_] at mem

theorem saturated_first {q : Data} (empty_ : q.deferred = {}) : Saturated q :=
  fun _ _ _ forced => (observed_iff ..).mpr (fun τ m => forced τ (no_edges empty_ m))

end ViveProofs.Inference.Bodies.Replacements
