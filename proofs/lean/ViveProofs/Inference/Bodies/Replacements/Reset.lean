-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Progress

/-! Rescanning a declaration clears exactly its own
    deferred equations. Every other body's source
    requirement can keep using its recorded pairs. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Snapshot Agenda)

def clear (q : Data) (i : Nat) : Data := {q with locals := {},deferred := q.deferred.erase i}

theorem clear_edges (q : Data) (i j : Nat) : edges (clear q i) j = if i = j then [] else edges q j := by
  by_cases h : i = j <;> simp [clear,edges,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_erase,h]

theorem retained (q : Data) (i j) : edges (clear q i) j ⊆ edges q j := by rw [clear_edges]; split <;> simp

theorem Supported.cleared (h : Supported (clear q i) j σ) (apart : i ≠ j) : Supported q j σ := by
  have eq := h.2
  unfold Holds at eq
  rw [clear_edges,if_neg apart] at eq
  exact ⟨h.1,eq⟩

theorem Satisfied.clear (h : Satisfied q σ) (i) : Satisfied (Replacements.clear q i) σ :=
  ⟨h.1,fun j e mem => h.2 j e (retained q i j mem)⟩

theorem Input.clear_ (h : Input allowed q) (i) : Input allowed (Replacements.clear q i) :=
  ⟨h.bounds,h.headers,by simp [Discovery.Locals,Replacements.clear],fun j e mem => h.edges j e (retained q i j mem),h.heads⟩

end ViveProofs.Inference.Bodies.Replacements
