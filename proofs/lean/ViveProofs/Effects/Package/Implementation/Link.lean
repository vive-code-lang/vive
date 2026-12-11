-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Package.Resolve
import ViveProofs.Effects.Bounds
import ViveProofs.Surface.Rewrite.Arrays
import Vive.Core.Result

/-! Shared caller grants and independent implementation promises
    through member selection and physical name resolution. -/
namespace ViveProofs.Effects.Package.Implementation
open Vive.Surface
open Vive.Surface.Package
open Vive.Core.Result (bind_ok)

def Allows (bound : Option (Array Token)) := ∃ ts, bound = some ts ∧ Permits ts

def Paired (shared : Member) (body : Option (Array Token)) (fn : FunctionDecl) :=
  fn.effects = some shared.effects ∧ fn.implementationEffects = body

def Compatible (shared : Member) (src : FunctionDecl) := Allows src.effects → Permits shared.effects

theorem shared_iff : sharedBody path shared name src = .ok fn ↔ Compatible shared src ∧
    fn = {src with effects := some shared.effects, implementationEffects := src.effects} := by
  have grant : src.effects.any (·.any (·.text == "spawn")) ↔ Allows src.effects := by
    cases src.effects <;> simp [Allows,Permits,←Array.any_toList]
  have match_ : shared.effects.any (·.text == "spawn") ↔ Permits shared.effects := by
    simp [Permits,←Array.any_toList]
  have condition : (src.effects.any (·.any (·.text == "spawn")) && !shared.effects.any (·.text == "spawn")) = true ↔
      ¬Compatible shared src := by simp only [Compatible,←grant,←match_]; simp
  unfold sharedBody
  split <;> rename_i flag
  · have bad := condition.mp flag
    exact ⟨fun h => by contradiction,fun h => (bad h.1).elim⟩
  · have fit : Compatible shared src := by
      exact Classical.byContradiction (fun h => flag (condition.mpr h))
    simp only [fit,true_and,pure_bind]
    exact ⟨fun h => (Except.ok.inj h).symm,fun h => by rw [h]; rfl⟩

private theorem resolution (pass : resolvedFn ctx fn required = .ok target) :
    target.effects = fn.effects ∧ target.implementationEffects = fn.implementationEffects ∧
      target.typeParameters = fn.typeParameters ∧ resolvedBody ctx fn.typeParameters fn.body = .ok target.body := by
  unfold resolvedFn at pass
  cases required <;> simp only [Bool.false_eq_true,↓reduceIte] at pass
  all_goals
    obtain ⟨_,_,pass⟩ := bind_ok pass
    obtain ⟨_,_,pass⟩ := bind_ok pass
    obtain ⟨_,body,pass⟩ := bind_ok pass
    cases pass
    exact ⟨rfl,rfl,rfl,body⟩

theorem resolved (pass : resolvedFn ctx fn required = .ok target) :
    target.effects = fn.effects ∧ target.implementationEffects = fn.implementationEffects ∧
      target.typeParameters = fn.typeParameters :=
  let ⟨a,b,c,_⟩ := resolution pass
  ⟨a,b,c⟩

theorem resolved_body (pass : resolvedFn ctx fn required = .ok target) :
    resolvedBody ctx fn.typeParameters fn.body = .ok target.body := (resolution pass).2.2.2

def original? (d : Decl) : Option FunctionBody :=
  match d.value with
  | .function f => some f.body
  | .implements _ xs => some (.statements xs)
  | _ => none

def Separate (m : Interface) (d : Decl) (f : FunctionDecl) (shared : Member) :=
  d.value = .function f ∧ d.isPublic = false ∧ d.name.text ∉ m.privateFinalizers ∧ m.members[d.name.text]? = some shared

structure Link (ctx : Vive.Surface.Package.Names) (d : Decl) (shared : Member) (body : Option (Array Token))
    (params : Array Token) (out : Decl) : Prop where
  name : ctx.resolve d.name = .ok out.name
  public : out.isPublic = (ctx.owner.schemes.contains d.name.text || shared.public)
  entry : ∃ fn src, out.value = .function fn ∧ Paired shared body fn ∧ fn.typeParameters = params ∧
    original? d = some src ∧ resolvedBody ctx params src = .ok fn.body

theorem Link.bounds (link : Link ctx d shared val params out) :
    ∃ fn, out.value = .function fn ∧ Paired shared val fn ∧ fn.typeParameters = params :=
  let ⟨fn,_,src,bnd,ps,_⟩ := link.entry
  ⟨fn,src,bnd,ps⟩

theorem separate (sel : Separate ctx.owner d fn shared) (pass : linkDeclaration ctx d = .ok out) :
    Compatible shared fn ∧ Link ctx d shared fn.effects fn.typeParameters out := by
  obtain ⟨eq,priv,ordinary,hit⟩ := sel
  have member : ctx.owner.members.contains d.name.text := by simp [Std.HashMap.contains_eq_isSome_getElem?,hit]
  simp [linkDeclaration,linkFunction,eq,priv,hit,member,ordinary] at pass
  obtain ⟨g,sel,pass⟩ := bind_ok pass
  obtain ⟨fit,rfl⟩ := shared_iff.mp sel
  obtain ⟨n,res,pass⟩ := bind_ok pass
  obtain ⟨next,made,pass⟩ := bind_ok pass
  cases pass
  obtain ⟨grant,promise,types,read⟩ := resolution made
  exact ⟨fit,res,rfl,next,fn.body,rfl,⟨grant,promise⟩,types,by simp [original?,eq],read⟩

theorem implements (impl : d.value = .implements ps body) (pass : linkDeclaration ctx d = .ok out) :
    ∃ shared, ctx.owner.members[d.name.text]? = some shared ∧ Link ctx d shared none #[] out := by
  simp only [linkDeclaration,linkFunction,impl] at pass
  split at pass <;> try contradiction
  rename_i shared eq
  split at pass <;> try contradiction
  simp [eq] at pass
  obtain ⟨_,_,pass⟩ := bind_ok pass
  obtain ⟨_,got,pass⟩ := bind_ok pass
  obtain ⟨next,made,pass⟩ := bind_ok pass
  cases pass
  obtain ⟨grant,promise,types,read⟩ := resolution made
  exact ⟨shared,eq,got,rfl,next,.statements body,rfl,⟨grant,promise⟩,types,by simp [original?,impl],read⟩

open ViveProofs.Surface.Rewrite (mapM_ok)

theorem declarations (pass : linked s m p u calls = .ok out) :
    ViveProofs.Surface.Rewrite.Paired (fun d r => linkDeclaration (linkContext s m p u calls) d = .ok r) u.declarations out.declarations := by
  unfold linked at pass
  obtain ⟨ds,read,pass⟩ := bind_ok pass
  cases pass
  exact (mapM_ok _ _ _).mp read

theorem linked_pair (pass : linked s m p u calls = .ok out) (mem : d ∈ u.declarations) (sel : Separate m d fn shared) :
    Compatible shared fn ∧ ∃ r ∈ out.declarations, Link (linkContext s m p u calls) d shared fn.effects fn.typeParameters r := by
  obtain ⟨r,hit,step⟩ := (declarations pass).mem_left mem
  obtain ⟨compat,body⟩ := separate sel step
  exact ⟨compat,r,hit,body⟩

end ViveProofs.Effects.Package.Implementation
