-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Physical
import ViveProofs.Effects.Package.Claims.Symbol

/-! A forwarding request in a linked unit originates at a source
    forwarding declaration with the same resolved physical name. -/
namespace ViveProofs.Effects.Package.Claims
open Vive.Surface Vive.Surface.Package
open Physical (Plain Target)
open Vive.Core.Result (bind_ok)

private theorem type_source (ok : resolveTypeDecl ctx d = .ok result) (some_ : Procedure result) : Procedure d := by
  unfold resolveTypeDecl at ok
  cases v : d.value <;> simp only [v,pure_bind] at ok
  case function f => exact ⟨f,v⟩
  all_goals
    repeat' obtain ⟨_,_,ok⟩ := bind_ok ok
    cases ok
    simp [Procedure] at some_

theorem select_function (ok : linkDeclaration ctx d = .ok out) (source : d.value = .function f) :
    ∃ g, g.body = f.body ∧ g.typeParameters = f.typeParameters ∧ linkFunction ctx d g = .ok out := by
  simp only [linkDeclaration,source] at ok
  cases hit : ctx.owner.members[d.name.text]? <;> simp only [hit,pure_bind] at ok
  · exact ⟨f,rfl,rfl,ok⟩
  split at ok
  · exact ⟨f,rfl,rfl,ok⟩
  obtain ⟨base,read,run⟩ := bind_ok ok
  have prev := (Implementation.shared_iff.mp read).2
  exact ⟨base,by rw [prev],by rw [prev],run⟩

private theorem plain_body {f : FunctionDecl} (h : Plain f.body) (flag : Bool) :
    Plain (if flag then {f with body := .provider n #[]} else f).body := by
  split <;> first | exact h | simp [Plain]

theorem placed (ok : linkFunction ctx d f = .ok out) :
    ctx.resolve d.name = .ok out.name ∧ ∃ g, out.value = .function g ∧ (Plain f.body → Plain g.body) := by
  unfold linkFunction at ok
  obtain ⟨name,read,ok⟩ := bind_ok ok
  obtain ⟨fn,pass,ok⟩ := bind_ok ok
  cases ok
  have via := (Physical.rewritten (Implementation.resolved_body pass)).1
  exact ⟨read,fn,rfl,fun h => via (plain_body h _)⟩

theorem callable (ok : linkDeclaration ctx d = .ok out) (source : d.value = .function f) :
    ctx.resolve d.name = .ok out.name ∧ ∃ g, out.value = .function g ∧ (Plain f.body → Plain g.body) := by
  obtain ⟨g,body,_,read⟩ := select_function ok source
  simpa [body] using placed read

theorem target_name (ok : linkDeclaration ctx d = .ok out) (src : d.value = .function f)
    (alias_ : f.body = .forwarding t bs) : ∃ n, ctx.resolve t = .ok n ∧ Target out n.text := by
  obtain ⟨g,body,_,read⟩ := select_function ok src
  simp [linkFunction,body,alias_] at read
  obtain ⟨_,_,read⟩ := bind_ok read
  obtain ⟨fn,pass,read⟩ := bind_ok read
  cases read
  have change_ := Implementation.resolved_body pass
  rw [body,alias_,resolvedBody] at change_
  obtain ⟨_,_,change_⟩ := bind_ok change_
  obtain ⟨n,get,change_⟩ := bind_ok change_
  exact ⟨n,get,fn,n,_,rfl,(Except.ok.inj change_).symm,rfl⟩

theorem original_function (ok : linkDeclaration ctx d = .ok out) (value : Procedure out) :
    Procedure d ∨ ∃ ps xs, d.value = .implements ps xs := by
  cases eq : d.value
  case function f => exact .inl ⟨f,eq⟩
  case implements ps xs => exact .inr ⟨ps,xs,rfl⟩
  all_goals
    simp [linkDeclaration,eq] at ok
    exact .inl (type_source ok value)

theorem forwarding (ok : linkDeclaration ctx d = .ok out) (target : Physical.Target out n) :
    ctx.resolve d.name = .ok out.name ∧ ∃ k, Physical.Target d k := by
  obtain ⟨g,t,bs,val,raw,_⟩ := target
  rcases original_function ok ⟨g,val⟩ with ⟨f,original⟩|⟨ps,xs,impl⟩
  · obtain ⟨name,_,found,plain_⟩ := callable ok original
    cases DeclValue.function.inj (found.symm.trans val)
    have alias_ : ¬Plain f.body := fun h => plain_ h t bs raw
    cases body : f.body <;> simp [Plain,body] at alias_
    exact ⟨name,_,_,_,_,original,body,rfl⟩
  obtain ⟨_,_,link⟩ := Implementation.implements impl ok
  obtain ⟨_,_,found,_,_,src,read⟩ := link.entry
  cases DeclValue.function.inj (found.symm.trans val)
  simp [Implementation.original?,impl] at src
  rw [←src] at read
  exact ((Physical.rewritten read).1 (by simp [Plain]) t bs raw).elim

theorem target_defined (req : Physical.Target d k) : LocalUnits.defines d := by
  obtain ⟨fn,_,_,eq,body,_⟩ := req
  cases fn
  cases body
  simp [LocalUnits.defines,eq]

end ViveProofs.Effects.Package.Claims
