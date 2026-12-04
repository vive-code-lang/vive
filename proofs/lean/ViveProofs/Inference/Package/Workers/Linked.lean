-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Package.Workers.Inputs
import ViveProofs.Inference.Package.Workers.Headers
import ViveProofs.Inference.Package.Archive.Producer

/-! An archived numeric definition joins the consumer under its
    defining package key. Derive the linked singleton, with its
    unchanged binder, parameters and result, from the exact
    definition that the producer emitted. -/

namespace ViveProofs.Inference.Package.Workers

open Vive.Surface Vive.Surface.Elaboration

open Vive.Surface.Package (Scope Interface SourceScheme RequiredUnits linked linkContext memberName)
open ViveProofs.Surface.Rewrite (bind_ok pure_ok)

def unitAfter (owner : Interface) (src : ParsedModule) (d : Decl) : ParsedModule :=
  {src with name := {src.name with text := owner.origin},declarations := #[d]}

def Resolved (s : Scope) (m : Interface) (p : String) (src : ParsedModule) (d : Decl) (out : ParsedModule) :=
  ∃ f b xs ys, Contract d f b ∧ f.body = .statements xs ∧ Change (linkContext s m p src {}) b xs ys ∧
    unitAfter m src (rename m d f ys) = out

theorem transferred (m : Interface) (ys : Array Stmt) (h : Contract d f b) :
    Contract (rename m d f ys) (update f ys) b := by
  obtain ⟨_,_,⟨types,effects,_⟩,rest⟩ := h
  exact ⟨rfl,rfl,⟨types,effects,ys,rfl⟩,rest⟩

private theorem resolve_step {s m p src} (one : src.declarations = #[d]) (h : Contract d f b)
    (body : f.body = .statements xs) (stored : m.schemes.contains d.name.text) (simple : Effects.Symbols.Simple d.name.text) :
    linked s m p src = .ok out ↔ ∃ ys, Change (linkContext s m p src {}) b xs ys ∧
      unitAfter m src (rename m d f ys) = out := by
  let ctx := linkContext s m p src {}
  have rule (a) := declaration_iff (ctx := ctx) (out := a) h body stored simple
    (context_absent (.inr stored) (by simp))
  unfold linked
  dsimp only
  change (do
    let ds ← src.declarations.mapM (Vive.Surface.Package.linkDeclaration ctx)
    return {src with name := {src.name with text := m.origin},declarations := ds}) = .ok out ↔ _
  rw [one]
  simp [-bind_pure_comp,bind_ok,pure_ok,rule,mapped,unitAfter]
  rfl

theorem linked_iff (h : Required m row d t) (hit : m.schemes[d.name.text]? = some t) (p : String) :
    linked s m p t.unit = .ok out ↔ Resolved s m p t.unit d out := by
  obtain ⟨_,_,parsed,_⟩ := h.source
  obtain ⟨_,one,f,b,c⟩ := h.header
  have active : m.schemes.contains d.name.text := by simp [Std.HashMap.contains_eq_isSome_getElem?,hit]
  have name := label parsed (by simp [one]) c.1
  constructor
  · intro ok
    obtain ⟨xs,body⟩ := c.2.2.1.2.2
    obtain ⟨ys,rule,eq⟩ := (resolve_step one c body active name).mp ok
    exact ⟨f,b,xs,ys,c,body,rule,eq⟩
  · rintro ⟨f,b,xs,ys,c,body,rule,eq⟩
    exact (resolve_step one c body active name).mpr ⟨ys,rule,eq⟩

theorem Resolved.contract (h : Resolved s m p src d out) :
    ∃ decl f b, out.declarations = #[decl] ∧ Contract decl f b ∧
      decl.name.text = memberName m.package m.name d.name.text ∧
      ∃ g, Contract d g b ∧ f.params = g.params ∧ f.result = g.result := by
  obtain ⟨f,b,xs,ys,c,_,_,rfl⟩ := h
  exact ⟨_,_,_,rfl,transferred m ys c,rfl,f,c,rfl,rfl⟩

structure Imported (s : Scope) (loaded : RequiredUnits) (m : Interface) (name : String)
    (d : Decl) (t : SourceScheme) (u : ParsedModule) (occupied : NameSet := {}) : Prop where
  bound : loaded.names.contains (memberName m.package m.name name)
  source : (RequiredUnits.path m name occupied,u) ∈ loaded.units
  resolved : Resolved s m (RequiredUnits.path m name occupied) t.unit d u

theorem Read.archived {key : String} (q : Read s locals (entries s) {} loaded occupied) (module_ : s.modules[key]? = some m)
    (external : m.origin ∉ locals) (required : Required m row d t) (hit : m.schemes[d.name.text]? = some t) :
    ∃ u, Imported s loaded m d.name.text d t u occupied := by
  obtain ⟨u,pass,mem⟩ := q.imported module_ hit external
  exact ⟨u,q.bound module_ hit,mem,(linked_iff required hit _).mp pass⟩

/-- The exact archived declaration emitted from the producer's
    source window becomes one of the consumer's linked units. -/
theorem transmitted {key : String} (h : Archive.Issued producer path text src d gap original)
    (check : Interface.fromApi producer.api = .ok m) (module_ : s.modules[key]? = some m)
    (external : m.origin ∉ locals) (req : Read s locals (entries s) {} loaded occupied) :
    ∃ d' t u, Archive.Rechecked producer m d.name.text (definition src gap) d' t ∧ Imported s loaded m d.name.text d' t u occupied := by
  obtain ⟨d',t,c⟩ := h.readback check
  have stored := c.stored
  rw [←c.name] at stored
  obtain ⟨u,h⟩ := req.archived module_ external c.valid stored
  exact ⟨d',t,u,c,by rwa [c.name] at h⟩

end ViveProofs.Inference.Package.Workers
