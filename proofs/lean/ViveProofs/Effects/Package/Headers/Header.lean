-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.CheckedSources
import ViveProofs.Effects.Package.Physical.External

/-! Each installed callable keeps the ordered parameter labels, modes,
    resolved nominal types, result and effect names of its shared header. -/
namespace ViveProofs.Effects.Package.Headers
open Vive.Surface Vive.Surface.Package
open ViveProofs.Surface.Rewrite (bind_ok mapM_spec Paired)

def Parameter (s : Scope) (m : Interface) (p : ParamDecl) (out : String × Ty) :=
  p.name.text = out.1 ∧ s.resolveTy m p.type.get! p.mode = .ok out.2

structure Header (s : Scope) (m : Interface) (f : Member) (out : FunctionType) : Prop where
  parameters : Paired (Parameter s m) f.params out.params
  modes : out.modes = f.params.map ParamDecl.mode
  result : s.resolveTy m f.result = .ok out.result
  effects : out.effects = f.effects.map Token.text

private def read (s : Scope) (m : Interface) (p : ParamDecl) : Result (String × Ty) := do
  return (p.name.text,← s.resolveTy m p.type.get! p.mode)

private theorem params_iff {f : Member} : f.params.mapM (read s m) = .ok args ↔ Paired (Parameter s m) f.params args := by
  apply mapM_spec
  rintro p _ ⟨label,ty⟩
  simp [read,Parameter,bind_ok,pure,Except.pure]
  exact and_comm

theorem resolved_iff {s : Scope} {m : Interface} {f : Member} {sig : FunctionType} : resolvedSignature s m f = .ok sig ↔ Header s m f sig := by
  change (do
    let ps ← f.params.mapM (read s m)
    let ty ← s.resolveTy m f.result
    pure (⟨ps,ty,f.params.map ParamDecl.mode,f.effects.map Token.text⟩ : FunctionType)) = .ok sig ↔ _
  simp only [bind_ok,params_iff,pure,Except.pure,Except.ok.injEq]
  constructor
  · rintro ⟨ps,types,ret,returns,rfl⟩
    exact ⟨types,rfl,returns,rfl⟩
  · rintro ⟨ps,modes,ret,eff⟩
    exact ⟨sig.params,ps,sig.result,ret,by rw [←modes,←eff]⟩

theorem Header.parameter {i : Nat} {p : ParamDecl} (h : Header s m f sig) (at_ : f.params[i]? = some p) :
    ∃ ty, sig.params[i]? = some (p.name.text,ty) ∧ sig.modes[i]? = some p.mode ∧ s.resolveTy m p.type.get! p.mode = .ok ty := by
  obtain ⟨lt,eq⟩ := Array.getElem?_eq_some_iff.mp at_
  have ok : i < sig.params.size := by rw [←h.parameters.1]; exact lt
  obtain ⟨name,ty⟩ := h.parameters.2 i lt ok
  refine ⟨sig.params[i].2,?_,by simp [h.modes,at_],?_⟩
  · rw [Array.getElem?_eq_getElem ok,←eq,name]
  · simpa [eq] using ty

end ViveProofs.Effects.Package.Headers
