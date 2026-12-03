-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Expansion
import ViveProofs.Effects.Publication

namespace ViveProofs.Effects.Link
open Vive.Surface
open Generation (InBody)
open Symbols (forwarding outputName)

structure Procedure (g : ModuleGraph) (u : UnitSource) (d : Decl) (fn : FunctionDecl) : Prop where
  unit : u ∈ g.modules
  source : d ∈ u.parsed.declarations
  value : d.value = .function fn
  closed : fn.typeParameters.isEmpty
  unique : Unique g u d

def Translated (g : ModuleGraph) (provider : Option Provider.Catalog) (opts : Frontend.Options)
    (u : UnitSource) (d : Decl) (fn : FunctionDecl) :=
  ∃ expanded, Expanded g provider opts expanded ∧ Renamed {g with modules := expanded} u d fn

/-- Link from one raw authored declaration to its emitted row.
    The source and output retain the same declaration site. A direct
    body keeps its effects, and a forwarder inherits a terminal bound. -/
structure Published (g : ModuleGraph) (provider : Option Provider.Catalog) (opts : Frontend.Options)
    (u : UnitSource) (d : Decl) (src : FunctionDecl) (m : CheckedModule) (row : CheckedFunction)
    (fn : FunctionDecl) : Prop where
  source : Procedure g u d src
  member : row ∈ m.functions
  name : row.decl.name.text = outputName g u d
  path : row.path = u.label
  site : row.decl.name.toSite = d.name.toSite
  value : row.decl.value = .function fn
  scopes : InBody src.body ↔ InBody fn.body
  direct : Forward.Terminal src → fn.effects = src.effects
  translated : Forward.Terminal src → Translated g provider opts u d fn
  alias : forwarding src → Routed g provider opts u d fn
  requires : NeedsSpawn m row.decl.name.text ↔ row.effects = #["spawn"]
  bound : d.isPublic ∨ fn.effects.isSome → row.effects = grants fn.effects

/-- Every uniquely named, non-template source function has a
    checked row after successful ordinary module admission. -/
theorem publish (ok : Frontend.admit g provider opts = .ok front) (ordinary : front.operations = none)
    (src : Procedure g u d f) : ∃ row fn, Published g provider opts u d f front.checked row fn := by
  obtain ⟨xs,link,expand,linked,exports,_,admission⟩ := prepared_units ok ordinary
  obtain ⟨v,member,raw⟩ := Visibility.Expansion.kept expand src.unit
  have unique := src.unique.expanded expand raw src.value
  obtain ⟨row,mem,fn,path,decl⟩ := emitted linked admission.source member (raw.kept d src.source (by simp [Visibility.Unprojected,src.value]))
    src.value src.closed unique
  have name : row.decl.name.text = outputName g u d := by
    simpa only [outputName,raw.name,qualification expand] using decl.name
  refine ⟨row,fn,src,mem,name,path.trans raw.path,decl.site,decl.value,decl.origin.scopes,
    decl.origin.direct,?_,?_,(reported_mask ok mem).1.symm,?_⟩
  · intro direct
    refine ⟨xs,expand,?_⟩
    simpa only [Renamed,Symbols.rename,raw.name] using decl.origin.renamed direct
  · intro alias
    refine ⟨xs,expand,?_⟩
    simpa only [Forwarded,Symbols.rename,key,raw.name] using decl.origin.chain alias
  · intro bound
    have annotation : Vive.Surface.Effects.annotation row = fn.effects := by simp [Vive.Surface.Effects.annotation,decl.value]
    rw [←annotation]
    apply reported_grants ok mem
    rcases bound with visible|explicit
    · rw [exports]
      exact (decl.visible visible).imp_right Or.inl
    · exact .inr (.inr (annotation ▸ explicit))

theorem Published.authored (h : Published g provider opts u d src m row fn) (direct : Forward.Terminal src)
    (bound : d.isPublic ∨ src.effects.isSome) : row.effects = grants src.effects := by
  rw [←h.direct direct] at bound ⊢
  exact h.bound bound

theorem Published.tokens (h : Published g provider opts u d src m row fn) (direct : Forward.Terminal src)
    (bound : d.isPublic ∨ src.effects.isSome) (shape : Mask (mask src.effects)) : row.effects = mask src.effects :=
  (h.authored direct bound).trans (mask_grants shape)

private theorem granted (ts) : grants ts = #["spawn"] ↔ "spawn" ∈ mask ts := by simp [grants]

/-- A public or explicitly annotated function needs spawn authority
    exactly when its original declaration contains the spawn grant. -/
theorem Published.authority (h : Published g provider opts u d src m row fn) (direct : Forward.Terminal src)
    (bound : d.isPublic ∨ src.effects.isSome) : NeedsSpawn m row.decl.name.text ↔ "spawn" ∈ mask src.effects := by
  rw [h.requires,h.authored direct bound,granted]

theorem Published.local_scope (h : Published g provider opts u d src m row fn) (task : InBody src.body) :
    Generation.LocalScope row := ⟨fn,h.value,h.scopes.mp task⟩

/-- Even a scope in an inactive branch requires the raw public
    declaration to spell spawn. -/
theorem source_scope (ok : Frontend.admit g provider opts = .ok front) (ordinary : front.operations = none)
    (src : Procedure g u d f) (pub : d.isPublic) (task : InBody f.body) : "spawn" ∈ mask f.effects := by
  obtain ⟨row,_,h⟩ := publish ok ordinary src
  have direct : Forward.Terminal f := by intro _ _ eq; simp [InBody,eq] at task
  exact (h.authority direct (.inl pub)).mp ⟨_,.here,.inr ⟨_,h.member,rfl,.inl (h.local_scope task)⟩⟩

/-- The reported grant of a public forwarder is the grant at the
    terminal declaration of its nonempty canonical resolution path. -/
theorem Published.forwarded (h : Published g provider opts u d src m row fn) (alias : forwarding src) (pub : d.isPublic) :
    ∃ xs pre leaf bound, Expanded g provider opts xs ∧ Collect {g with modules := xs} pre ∧
      Forward.Below pre.all leaf (key g u d) ∧ Annotation g leaf bound ∧
      row.effects = grants bound ∧ (NeedsSpawn m row.decl.name.text ↔ "spawn" ∈ mask bound) := by
  obtain ⟨xs,pre,leaf,raw,run,build,path,_,_,inherits,origin⟩ := (h.alias alias).terminal
  have bound := h.bound (.inl pub)
  rw [inherits.2] at bound
  exact ⟨xs,pre,leaf,_,run,build,path,origin,bound,by rw [h.requires,bound,granted]⟩

end ViveProofs.Effects.Link
