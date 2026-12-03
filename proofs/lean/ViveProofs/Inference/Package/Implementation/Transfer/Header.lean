-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Implementation.Transfer.Encoded
import ViveProofs.Inference.Package.Implementation.Transfer.Loans

/-! Interpreting a reloaded contract in the declaring scope
    gives the same ordered nominal types, modes, effects and
    result. Adding loan annotations leaves this resolution intact. -/

namespace ViveProofs.Inference.Package.Implementation.Transfer

open Vive.Surface Vive.Surface.Package

open ViveProofs.Surface.Rewrite (Paired)
open ViveProofs.Effects.Package
open Publication (loanOrigins)

@[simp] theorem restored_restored (t : TypeRef) : restored (restored t) = restored t := by cases t <;> rfl

def EqualInput (p q : ParamDecl) :=
  p.name.text = q.name.text ∧ p.mode = q.mode ∧ restored p.type.get! = restored q.type.get!

structure EqualHeader (f g : Member) : Prop where
  params : Paired EqualInput f.params g.params
  result : restored f.result = restored g.result
  effects : f.effects.map Token.text = g.effects.map Token.text

theorem EqualHeader.header (h : EqualHeader f g) (src : Effects.Package.Headers.Header s m f logical) :
    Effects.Package.Headers.Header s m g logical := by
  obtain ⟨args,ret,eff⟩ := h
  refine ⟨⟨args.1.symm.trans src.parameters.1,?_⟩,?_,?_,src.effects.trans eff⟩
  · intro i l r
    have old : i < f.params.size := args.1.symm ▸ l
    obtain ⟨name,mode,ty⟩ := args.2 i old l
    obtain ⟨key,t⟩ := src.parameters.2 i old r
    refine ⟨name.symm.trans key,?_⟩
    rw [←mode,←resolved s m g.params[i].type.get!,←ty,resolved]
    exact t
  · rw [src.modes]
    apply Array.ext (by simp [args.1])
    intro i a b
    rw [Array.getElem_map,Array.getElem_map]
    exact (args.2 i _ _).2.1
  · rw [←resolved s m g.result,←ret,resolved]
    exact src.result

theorem Copied.same (h : Copied f g) : EqualHeader f g := by
  refine ⟨?_,by simp [h.result],h.header.effects.symm⟩
  rw [h.params]
  refine ⟨by simp,?_⟩
  intro i a b
  rw [Array.getElem_map]
  simp [EqualInput,copy,decoded]

theorem loan_header (f : Member) (ls : Array ResidentInput) : EqualHeader f (loanOrigins f ls) := by
  refine ⟨⟨(loan_size ..).symm,?_⟩,rfl,rfl⟩
  intro i a b
  have eq := origin_position f ls i
  rw [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem b] at eq
  rw [Option.some.inj eq]
  exact ⟨rfl,rfl,rfl⟩

theorem Copied.resolves (h : Copied (loanOrigins f ls) g) (declared : Effects.Package.Headers.Header s m f logical) :
    resolvedSignature s m g = .ok logical :=
  Effects.Package.Headers.resolved_iff.mpr (h.same.header ((loan_header f ls).header declared))

theorem Copied.position {i : Nat} (h : Copied (loanOrigins f ls) g) (param : f.params[i]? = some p) :
    g.params[i]? = some (copy (fill (inherited f.params ls.toList i) p)) := by
  rw [h.params,Array.getElem?_map,origin_position,param]
  rfl

theorem Copied.annotated {i : Nat} (h : Copied (loanOrigins f ls) g) (param : f.params[i]? = some p)
    (source : p.origin = some label_) : g.params[i]? = some (copy p) := by
  rw [h.params,Array.getElem?_map,authored_origin param source]
  rfl

end ViveProofs.Inference.Package.Implementation.Transfer
