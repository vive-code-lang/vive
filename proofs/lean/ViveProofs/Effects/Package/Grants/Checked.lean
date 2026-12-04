-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Grants.Witness
import ViveProofs.Effects.Package.Prototypes.Index
import ViveProofs.Inference.Templates.Gather

/-! An explicitly annotated function is monomorphic in every
    admitted unit. The authority checker publishes one spawn
    mask per physical name, shared by every row at that name. -/
namespace ViveProofs.Effects.Package.Grants
open Vive.Surface Vive.Surface.Package
open Inference.Templates (collect_headers candidate_iff)
open Vive.Core.Result (bind_ok)

theorem Explicit.monomorphic (kind : Explicit d fn) (ok : Admits us ext pub mod)
    (mem : Physical.Present us p d) (val : d.value = .function fn) : fn.typeParameters = #[] := by
  rcases kind with ⟨_,h⟩|marked
  · exact h
  obtain ⟨_,_,_,read,_⟩ := ok
  unfold Elaboration.checkPrepared at read
  obtain ⟨_,found,_⟩ := bind_ok read
  obtain ⟨u,unit,decl⟩ := mem
  by_cases pos : 0 < fn.typeParameters.size
  · have hit := (candidate_iff d fn _).mpr ⟨val,Array.getElem?_eq_getElem pos⟩
    have scheme := (collect_headers found).1 (p,u) unit d decl fn _ hit
    simp [scheme.1.2.1] at marked
  exact Array.size_eq_zero_iff.mp (by omega)

theorem Witness.checked (src : Witness us n tokens) (ok : Admits us ext pub mod) :
    ∃ f ∈ mod.functions, f.decl.name.text = n ∧ f.effects = Effects.grants (some tokens) := by
  obtain ⟨p,d,fn,mem,name,val,explicit_,grant⟩ := src
  obtain ⟨row,in_,_,decl⟩ := mem.checked val (explicit_.monomorphic ok mem val) ok.source
  have ann : Vive.Surface.Effects.annotation row = fn.effects := by simp [Vive.Surface.Effects.annotation,decl,val]
  have bound : Bounded pub row := by
    rcases explicit_ with h|h
    · exact .inl (by rw [decl]; exact h.1)
    · exact .inr (.inr (ann ▸ h))
  refine ⟨row,in_,by rwa [decl],?_⟩
  rw [ok.grants in_ bound,ann]
  simp only [Effects.grants,mask,grant,Option.getD_some]

theorem agree (ok : Admits us ext pub mod) (first : f ∈ mod.functions) (second : g ∈ mod.functions)
    (eq : f.decl.name.text = g.decl.name.text) : f.effects = g.effects := by
  have first_ := ok.source.authority _ first
  rw [eq] at first_
  have same_ := first_.trans (ok.source.authority _ second).symm
  rcases ok.mask first with a|a <;> rcases ok.mask second with b|b <;> simp [a,b] at same_ ⊢

def Advertised (s : Scope) (m : CheckedModule) :=
  ∀ f ∈ m.functions, ∀ toks, Promise s f.decl.name.text toks → f.effects = Effects.grants (some toks)

theorem Grounded.advertised (src : Grounded s us) (ok : Admits us ext pub mod) : Advertised s mod := by
  intro f mem toks claim
  have plain : Inference.Persistence.Original f.decl.name.text := by
    obtain ⟨m,n,_,_,_,_,eq,_⟩ := claim
    rw [eq]
    exact Inference.Persistence.original_of_name (Preparation.member_dollar_free _ _ _)
  obtain ⟨p,fn,loc,val⟩ := Prototypes.authored_function ok mem plain
  obtain ⟨row,member,eq,mask_⟩ := (src p _ fn toks loc val claim).checked ok
  exact (agree ok mem member eq.symm).trans mask_

end ViveProofs.Effects.Package.Grants
