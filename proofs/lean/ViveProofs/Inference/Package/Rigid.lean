-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Closed
import ViveProofs.Inference.Templates.Instances

/-! The package checker substitutes one fresh rigid identity for the
    numeric binder at every dependent position. It retains the
    authored procedure name and lexical structure. -/

namespace ViveProofs.Inference.Package

open Vive.Surface Vive.Surface.Elaboration

open Templates (plan Specialized instantiate_iff)
open Elaboration.Templates (collect calls instantiate)
open ViveProofs.Surface.Rewrite (bind_ok)

private theorem long (t : NumericTemplate) : 5 < t.rigid.spelling.length := by
  simp [NumericTemplate.rigid,Ty.spelling,String.length_append]
  change 5 < 19 + t.binder.text.length + 1
  omega

private theorem rigid_longer (t : NumericTemplate) (n : String) (short : n.length ≤ 5) :
    t.rigid.spelling ≠ n := by
  intro h
  have := long t
  rw [h] at this
  omega

theorem rigid_ne_bool (t : NumericTemplate) : t.rigid ≠ Ty.named "Bool" := fun h =>
  rigid_longer t "Bool" (by decide) (congrArg Ty.spelling h)

theorem rigid_named (t : NumericTemplate) : Templates.Named {} t.rigid := by
  have notBuiltin (n : String) (h : n.length ≤ 5) := rigid_longer t n h
  simp [Templates.Named,TypeEnv.asType,Intrinsic.lookup?,TypeEnv.declared,Intrinsic.boolean,Intrinsic.view?,
    notBuiltin "Bytes" (by decide),notBuiltin "bytes" (by decide),notBuiltin "Words" (by decide),
    notBuiltin "words" (by decide),notBuiltin "Bool" (by decide),notBuiltin "bool" (by decide),
    notBuiltin "Word" (by decide),notBuiltin "word" (by decide)]
  cases Intrinsic.integer? t.rigid.spelling <;> rfl

/-- The work item checked before publishing a package definition. -/
def Opened (path : String) (src : ParsedModule) (t : NumericTemplate) (w : Work) (a : Ty) :=
  a = t.rigid ∧ Specialized {} t a t.decl.name.text w.decl ∧
    w.path = path ∧ w.decl.value = .function w.function ∧ w.heads = src.statementHeads

theorem Opened.unique (x : Opened path src t w a) (y : Opened path src t v b) : (w,a) = (v,b) := by
  obtain ⟨rfl,sp,p,f,h⟩ := x
  obtain ⟨rfl,sq,q,g,i⟩ := y
  have eq := Except.ok.inj (((instantiate_iff ..).mpr sp.1).symm.trans ((instantiate_iff ..).mpr sq.1))
  have same := DeclValue.function.inj (f.symm.trans ((congrArg Decl.value eq).trans g))
  cases w; cases v; simp_all

private theorem scanned (ok : schemeWork path src d = .ok out) :
    ∃ ts, collect #[(path,src)] {} (scope d) = .ok ts ∧ calls {} (ts.get! d.name.text) ts.contains = .ok #[] := by
  unfold schemeWork at ok
  obtain ⟨ts,header,ok⟩ := bind_ok.mp ok
  obtain ⟨refs,read,ok⟩ := bind_ok.mp ok
  by_cases h : refs.isEmpty
  · exact ⟨ts,header,by rwa [Array.isEmpty_iff.mp h] at read⟩
  simp only [h,↓reduceIte] at ok
  cases ok

theorem Contract.opened (c : Contract d fn b) (one : src.declarations = #[d])
    (isolated : SelfContained path d fn b) :
    ∃ w a, schemeWork path src d = .ok (w,a) ∧ Opened path src (plan {} path d fn b) w a := by
  let t := plan {} path d fn b
  have ⟨header,refs⟩ := (c.collect one path).mpr ⟨isolated,rfl⟩
  have hit : (sole path d fn b)[d.name.text]? = some t := by simp [sole,t]
  obtain ⟨decl,sub,spec⟩ := (Templates.collected header hit).close (rigid_named t) d.name.text
  obtain ⟨g,val,_⟩ := spec.2
  refine ⟨⟨path,decl,g,src.statementHeads⟩,t.rigid,?_,rfl,spec,rfl,val,rfl⟩
  unfold scope at header
  rw [sole_entry] at refs
  unfold t at sub
  simp only [schemeWork,header,sole_entry,refs,sub,val,Bind.bind,Except.bind,pure,Except.pure,t]
  rfl

theorem Contract.work_iff (c : Contract d fn b) (one : src.declarations = #[d]) (path : String)
    (w : Work) (a : Ty) :
    schemeWork path src d = .ok (w,a) ↔
      SelfContained path d fn b ∧ Opened path src (plan {} path d fn b) w a := by
  constructor
  · intro ok
    obtain ⟨_,h⟩ := scanned ok
    have ready := ((c.collect one path).mp h).1
    obtain ⟨u,x,eq,contract⟩ := c.opened one ready
    cases Except.ok.inj (eq.symm.trans ok)
    exact ⟨ready,contract⟩
  · rintro ⟨ready,contract⟩
    obtain ⟨u,x,eq,h⟩ := c.opened one ready
    rwa [h.unique contract] at eq

end ViveProofs.Inference.Package
