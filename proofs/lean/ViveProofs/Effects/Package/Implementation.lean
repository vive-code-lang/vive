-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Package.Implementation.Link
import ViveProofs.Effects.Publication

/-! The call contract and a separately written implementation bound
    hold together at the returned pipeline, including recursive calls. -/
namespace ViveProofs.Effects.Package.Implementation
open Vive.Surface
open Vive.Surface.Package

structure Honors (m : CheckedModule) (f : CheckedFunction) (shared : Member) (body : Option (Array Token)) : Prop where
  advertised : "spawn" ∈ f.effects ↔ Permits shared.effects
  closed : ¬Permits shared.effects → ¬NeedsSpawn m f.decl.name.text
  implementation : ∀ ts, body = some ts → ¬Permits ts → ¬UsesSpawn m.types m f
  callers : Permits shared.effects → ∀ g ∈ m.functions, Path m g.decl.name.text f.decl.name.text → "spawn" ∈ g.effects

theorem honors (effects : CheckedEffects units pub m) (member : f ∈ m.functions)
    (eq : f.decl.value = .function fn) (paired : Paired shared body fn) : Honors m f shared body := by
  have declaration : Declared f ↔ Permits shared.effects := by
    simp [Declared,Vive.Surface.Effects.annotation,eq,paired.1,Permits]
  have bound : Bounded pub f := .inr (.inr (by simp [Vive.Surface.Effects.annotation,eq,paired.1]))
  have effective := (effects.bounds f member bound).trans declaration
  refine ⟨effective,fun pure_ req => pure_ (effective.mp ((effects.authority f member).mpr req)),?_,?_⟩
  · exact fun ts explicit_ limit => effects.limits f member ⟨fn,ts,eq,paired.2.trans explicit_,limit⟩
  · intro spawn g mem route
    apply (effects.authority g mem).mpr
    exact ⟨f.decl.name.text,route,.inr ⟨f,member,rfl,.inr (declaration.mpr spawn)⟩⟩

theorem Link.honored (link : Link ctx d shared body #[] out) (checked : CheckedEffects units pub m)
    (unit : (path,u) ∈ units) (hit : out ∈ u.declarations) :
    ∃ row ∈ m.functions, row.path = path ∧ row.decl = out ∧ Honors m row shared body := by
  obtain ⟨fn,src,paired,types⟩ := link.bounds
  let w : Elaboration.Work := ⟨path,out,fn,u.statementHeads⟩
  have original : Generation.Authored units w := ⟨(path,u),unit,out,hit,fn,src,by simp [types],rfl⟩
  obtain ⟨row,member,home,decl⟩ := checked.order.authored original
  exact ⟨row,member,home,decl,honors checked member (by rw [decl]; exact src) paired⟩

/-- The original header still binds all callers, including a caller
    reached by a recursive path. An explicit empty implementation
    excludes lexical task scopes and calls to a granted name. -/
theorem linked_implementation (read : linked s m p u calls = .ok out) (mem : d ∈ u.declarations)
    (sel : Separate m d fn shared) (concrete : fn.typeParameters = #[]) (unit : (p,out) ∈ units)
    (ok : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok final_) :
    Compatible shared fn ∧ ∃ r ∈ final_.checked.functions, r.path = p ∧
      (linkContext s m p u calls).resolve d.name = .ok r.decl.name ∧ Honors final_.checked r shared fn.effects := by
  obtain ⟨fit,_,hit,paired⟩ := linked_pair read mem sel
  rw [concrete] at paired
  obtain ⟨row,present,home,same,valid⟩ := paired.honored (pipeline ok).source unit hit
  exact ⟨fit,row,present,home,same.symm ▸ paired.name,valid⟩

theorem linked_implements (read : linked s m p u calls = .ok out) (mem : d ∈ u.declarations)
    (impl : d.value = .implements ps body) (unit : (p,out) ∈ units)
    (ok : Pipeline.checkUnits units imports provider pub ext one refusal params = .ok final_) :
    ∃ shared, m.members[d.name.text]? = some shared ∧ ∃ r ∈ final_.checked.functions, r.path = p ∧
      (linkContext s m p u calls).resolve d.name = .ok r.decl.name ∧ Honors final_.checked r shared none := by
  obtain ⟨_,hit,step⟩ := (declarations read).mem_left mem
  obtain ⟨shared,lookup,paired⟩ := implements impl step
  obtain ⟨row,present,home,same,valid⟩ := paired.honored (pipeline ok).source unit hit
  exact ⟨shared,lookup,row,present,home,same.symm ▸ paired.name,valid⟩

end ViveProofs.Effects.Package.Implementation
