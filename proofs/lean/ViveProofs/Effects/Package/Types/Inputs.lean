-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Types.Meaning
import ViveProofs.Effects.Package.Headers.Header

/-! Interpret a member as ordered input labels, access modes and
    physical types, plus one result. These components determine its
    loaded declaration together with the ordered effect names. -/
namespace ViveProofs.Effects.Package.Types
open Vive.Surface Vive.Surface.Package
open ViveProofs.Surface.Rewrite (Paired)

structure Input where
  label : String
  mode : ParamMode
  ty : Ty

def Input.entry (p : Input) := (p.label,p.ty)

structure Position (s : Scope) (m : Interface) (p : ParamDecl) (x : Input) : Prop where
  label : p.name.text = x.label
  mode : p.mode = x.mode
  typed : ∃ ref, p.type = some ref ∧ Meaning s m p.mode ref x.ty

theorem Position.actual (coh : Coherent s) (slot : Position s m p x) : Headers.Parameter s m p x.entry := by
  obtain ⟨ref,eq,t⟩ := slot.typed
  refine ⟨slot.label,?_⟩
  rw [eq]
  exact t.actual coh

structure Contract (s : Scope) (m : Interface) (f : Member) (xs : Array Input) (ret : Ty) : Prop where
  inputs : Paired (Position s m) f.params xs
  result : Meaning s m .value f.result ret

def physical (xs : Array Input) (ret : Ty) (f : Member) : FunctionType :=
  ⟨xs.map Input.entry,ret,xs.map Input.mode,f.effects.map Token.text⟩

theorem Contract.actual (coh : Coherent s) (h : Contract s m f xs ret) :
    resolvedSignature s m f = .ok (physical xs ret f) := by
  apply Headers.resolved_iff.mpr
  refine ⟨⟨by simp [physical,h.inputs.1],?_⟩,?_,h.result.actual coh,rfl⟩
  · intro i a b
    have pos : i < xs.size := h.inputs.1 ▸ a
    simpa only [physical,Array.getElem_map] using (h.inputs.2 i a pos).actual coh
  · change xs.map Input.mode = f.params.map ParamDecl.mode
    apply Array.ext (by simp [h.inputs.1])
    intro i a b
    rw [Array.getElem_map,Array.getElem_map]
    exact (h.inputs.2 i _ _).mode.symm

end ViveProofs.Effects.Package.Types
