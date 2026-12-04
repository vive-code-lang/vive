-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Probe
import ViveProofs.Inference.Bodies.Replacements.Remember

/-! Observing an assignment destination compresses links and
    registers the current reader. It preserves the forest's
    choices and all equations recorded for deferred writes. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot observe)
open Discovery (width fits)

def seen (q : Snapshot old) (i : Var) := (observe i q).2

theorem known {q : Snapshot old} (h : (observe i q).1 = some t) : ∀ σ, fits q σ → σ i = t :=
  (Unification.known_iff ..).mp h

theorem preserved {q : Snapshot old} (h : Satisfied q σ) (i : Var) : Satisfied (seen q i) σ :=
  ⟨((q.forest.find i).preserves.models σ).mpr h.1,h.2⟩

theorem progress {q : Snapshot old} (h : Input allowed q) (i : Var) : Progress allowed q (seen q i) := by
  obtain ⟨s,locals⟩ := Discovery.observe_keeps h.bounds i
  exact h.after s.grows locals

theorem Start.observe {q : Snapshot old} (h : Start allowed q σ w) (i : Var) : Start allowed (seen q i) σ w :=
  ⟨(progress h.input i).input,preserved h.satisfies i,h.places⟩

theorem Trace.observed {q : Snapshot old} (h : Trace allowed (seen q i) z σ w pred) (info : Input allowed q) :
    Trace allowed q z σ w pred := by
  have step := Replacements.progress info i
  obtain ⟨τ,m,p⟩ := h.build
  exact ⟨step.then h.progress,⟨τ,⟨m.satisfies,fun j b => m.agreement _ (step.extended b)⟩,p⟩,h.reflect⟩

end ViveProofs.Inference.Bodies.Replacements
