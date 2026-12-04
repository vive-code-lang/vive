-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Resolution
import ViveProofs.Effects.Authority

namespace ViveProofs.Effects.Link
open Vive.Surface Vive.Surface.Resolve
open Symbols (rename outputName forwarding)

/-- The function at its original declaration site in the linked units.
    A public bound survives dependency privatization via the export set. -/
structure Declaration (g : ModuleGraph) (u : UnitSource) (d : Decl) (src : FunctionDecl)
    (exports : Std.HashSet String) (out : Decl) (actual : FunctionDecl) : Prop where
  name : out.name.text = outputName g u d
  site : out.name.toSite = d.name.toSite
  visible : d.isPublic → out.isPublic ∨ out.name.text ∈ exports
  value : out.value = .function actual
  origin : Origin g u d src actual
  root : u.parsed.name.text = g.root → out.isPublic = d.isPublic

theorem unqualified {g : ModuleGraph} (ok : linkGraph g hasLibrary = .ok linked)
    (direct : (Names.collect g).qualifiedTypes = false) : ∃ pre, Collect g pre ∧ linked = pre.linked := by
  unfold linkGraph at ok
  obtain ⟨_,_,ok⟩ := Vive.Core.Result.bind_ok ok
  obtain ⟨⟨link,all,fs⟩,units,ok⟩ := Vive.Core.Result.bind_ok ok
  dsimp only at ok
  rw [direct] at ok
  exact ⟨_,units,(Except.ok.inj ok).symm⟩

theorem linked (ok : linkGraph g hasLibrary = .ok out) (unit : u ∈ g.modules)
    (source : d ∈ u.parsed.declarations) (shape : d.value = .function fn) (only : Unique g u d) :
    ∃ r f, Placed u r out.units ∧ Declaration g u d fn out.publicDeclarations r f := by
  cases q : (Names.collect g).qualifiedTypes with
  | false =>
    obtain ⟨pre,run,rfl⟩ := unqualified ok q
    obtain ⟨r,made,place,req⟩ := collected run u unit d source
    simp [rename,q,pure,Except.pure] at made
    cases made
    have direct : ¬forwarding fn := fun h => by have := (req fn shape h).1; simp [q] at this
    have raw : Renamed g u d fn := ⟨d,by simp [rename,q,pure,Except.pure],shape⟩
    exact ⟨_,_,place,by simp [outputName,q],rfl,Or.inl,shape,.self direct raw,fun _ => rfl⟩
  | true =>
    obtain ⟨pre,state,run,checked,eq⟩ := Forward.member ok q
    obtain ⟨r,made,place,req⟩ := collected run u unit d source
    have hdr := Symbols.header unit shape made
    obtain ⟨actual,body,origin⟩ := resolved only q run (Forward.valid checked) hdr made req
    let entry := Resolve.replace g.root u.parsed.name.text state r
    have label : entry.name = r.name := same_name ..
    have name : entry.name.text = outputName g u d := by rw [label,hdr.1]
    have home (eq : u.parsed.name.text = g.root) : entry.isPublic = d.isPublic := by
      cases local_ : state.resolved[r.name.text]? <;> simpa [entry,eq,Resolve.replace,forwardedDecl,local_] using hdr.2.2.1
    refine ⟨entry,actual,?_,name,by rw [label,hdr.2.1],?_,body,origin,home⟩
    · rw [eq]
      exact place.replace
    intro public_
    right
    rw [name]
    apply (Visibility.public_iff ok).mpr
    refine ⟨u,unit,d,source,public_,d.name,by simp [members,shape],?_⟩
    simp only [shape,isType,Symbols.function_key,Symbols.root,outputName,q,↓reduceIte]

/-- An ordinary declaration in the linked units has a corresponding
    checked row in the same source path. -/
theorem emitted (ok : linkGraph g hasLibrary = .ok link) (effects : CheckedEffects link.units link.publicDeclarations m)
    (unit : u ∈ g.modules) (source : d ∈ u.parsed.declarations) (shape : d.value = .function fn)
    (closed : fn.typeParameters.isEmpty) (only : Unique g u d) :
    ∃ r ∈ m.functions, ∃ actual, r.path = u.label ∧ Declaration g u d fn link.publicDeclarations r.decl actual := by
  obtain ⟨out,actual,⟨src,within,_,seen⟩,found⟩ := linked ok unit source shape only
  let w : Elaboration.Work := ⟨u.label,out,actual,src.statementHeads⟩
  have work : Generation.Authored link.units w :=
    ⟨_,within,_,seen,actual,found.value,found.origin.parameters ▸ closed,rfl⟩
  obtain ⟨f,mem,path,same⟩ := effects.order.authored work
  exact ⟨f,mem,actual,path,same.symm ▸ found⟩

end ViveProofs.Effects.Link
