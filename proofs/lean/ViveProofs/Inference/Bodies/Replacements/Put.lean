-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Probe

/-! Installing a probed value gives the source binding its
    actual discovery cell. This holds for ordinary local
    declarations and immutable count indices. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot)
open Discovery (width introduce)

def put (name : Token) (pair : Var × Snapshot old) := introduce pair.2 name pair.1

theorem Input.introduce {q : Snapshot old} (h : Input allowed q) (i : Var) (t : Token) (b : i < width q) :
    Progress allowed q (Discovery.introduce q t i) := by
  have locals := (Discovery.introduce_inputs h.inputs t b).locals
  exact ⟨⟨h.bounds,h.headers,locals,h.edges,h.heads⟩,rfl,Nat.le_refl _,rfl,fun _ x => x,fun _ x => x,fun _ _ x => x⟩

theorem Sample.put_view (h : Sample q σ pair t law) (name : Token) (idx : Bool) (τ : Assignment) :
    view (put name pair) τ (Blocks.install w name.text t idx) = Blocks.install (view q τ w) name.text (τ pair.1) idx := by
  rw [put,writing,h.same]

theorem Sample.put (h : Sample q σ pair t law) (entry : Start allowed q σ w) (name : Token) (idx : Bool) :
    Trace allowed q (Replacements.put name pair) σ (Blocks.install w name.text t idx) (fun τ => law τ (τ pair.1)) := by
  obtain ⟨τ,m,eq⟩ := h.extends_ entry.input entry.satisfies
  have state := h.progress entry.input
  have placed : Places (Replacements.put name pair) τ (Blocks.install w name.text t idx) := by
    unfold Places
    have kept : view q τ w = w := (entry.input.captures σ τ m.agreement).trans entry.places
    rw [h.put_view,kept,eq]
  exact ⟨state.then (state.input.introduce _ name h.read.allocated),⟨τ,⟨m.satisfies,m.agreement⟩,placed⟩,
    fun _ v => h.reflect entry.satisfies v.1⟩

end ViveProofs.Inference.Bodies.Replacements
