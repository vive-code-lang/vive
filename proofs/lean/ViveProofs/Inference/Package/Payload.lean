-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Admission
import ViveProofs.Inference.Package.Text

/-! The payload transported by a package carries its original isolated
    declaration, source text and the requirements of its rigid check. -/

namespace ViveProofs.Inference.Package

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (SourceScheme schemeHeader isolatedScheme sourceScheme)
open Authoring (Document)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

def Payload (path : String) (doc : Document) (src : ParsedModule) (d : Decl) (out : SourceScheme) :=
  out.unit = isolatedScheme src d ∧ SourceText doc src d out.source ∧
    ∃ fn b, Contract d fn b ∧ Accepted path out.unit d fn b out.requirements

private theorem ignored (a : Except String α) : discard a = .ok () ↔ ∃ x, a = .ok x := by
  cases a <;> simp [discard,Functor.mapConst,Functor.map,Except.map]

private theorem isolated (src : ParsedModule) (d : Decl) :
    (∃ k, Header (isolatedScheme src d) k) ↔ ∃ fn b, Contract d fn b := by simp [Header,isolatedScheme]

theorem payload_iff (path : String) (doc : Document) (src : ParsedModule) (d : Decl) (out : SourceScheme) :
    sourceScheme path doc src d = .ok out ↔ Payload path doc src d out := by
  unfold sourceScheme
  rw [Templates.Lexical.unit_bind, ignored]
  simp only [header_iff,isolated,bind_ok,pure_ok,text_iff]
  constructor
  · rintro ⟨⟨fn,b,header⟩,raw,text,r,ok,rfl⟩
    exact ⟨rfl,text,fn,b,header,(header.check_iff (src := isolatedScheme src d) rfl path r).mp ok⟩
  · rintro ⟨unit,text,fn,b,header,ok⟩
    rw [unit] at ok
    refine ⟨⟨fn,b,header⟩,out.source,text,_,(header.check_iff (src := isolatedScheme src d) rfl path _).mpr ok,?_⟩
    rw [←unit]

theorem Payload.typed (h : Payload path doc src d out) :
    ∃ fn b w f, let t := Templates.plan {} path d fn b
      Contract d fn b ∧ SelfContained path d fn b ∧ Opened path out.unit t w t.rigid ∧
      Solved w t.rigid f out.requirements ∧ f.decl = w.decl ∧ Templates.PublishedTypes t t.rigid f := by
  obtain ⟨_,_,fn,b,header,ok⟩ := h
  obtain ⟨w,f,typed⟩ := ok.types
  exact ⟨fn,b,w,f,header,ok.1,typed⟩

end ViveProofs.Inference.Package
