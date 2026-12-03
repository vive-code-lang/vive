-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Link.Translation

namespace ViveProofs.Effects.Link
open Vive.Surface
open Symbols (canonical)
open Visibility (Expansion Expands)

private theorem types (read : Expands u v) : Symbols.exportsTypes v ↔ Symbols.exportsTypes u := by
  constructor
  · rintro ⟨d,mem,ext⟩
    rcases read.source _ mem with original|⟨_,_,_,_,_,_,_,val,_⟩
    · exact ⟨d,original,ext⟩
    · simp [Symbols.external,val] at ext
  · rintro ⟨d,mem,ext⟩
    refine ⟨d,read.kept _ mem ?_,ext⟩
    intro _ _ eq
    simp [Symbols.external,eq] at ext

/-- Projection groups create getters. Module cardinality and the
    public record/resource declarations determine qualification. -/
theorem qualification (read : Expansion g units provider opts) :
    (Resolve.Names.collect {g with modules := units}).qualifiedTypes = (Resolve.Names.collect g).qualifiedTypes := by
  have size := ((ViveProofs.Surface.Rewrite.mapM_ok ..).mp read).1
  apply Bool.eq_iff_iff.mpr
  simp only [Symbols.qualified,size]
  apply or_congr_right
  constructor
  · rintro ⟨v,mem,ext⟩
    obtain ⟨u,hit,expanded⟩ := read.source mem
    exact ⟨u,hit,(types expanded).mp ext⟩
  · rintro ⟨u,mem,ext⟩
    obtain ⟨v,hit,expanded⟩ := read.kept mem
    exact ⟨v,hit,(types expanded).mpr ext⟩

/-- Projection expansion preserves the unique resolution of an
    ordinary procedure across all imports. -/
theorem Unique.expanded (one : Unique g u d) (read : Expansion g units provider opts)
    (origin : Expands u v) (decl : d.value = .function f) : Unique {g with modules := units} v d := by
  intro mod hit e seen t label eq
  obtain ⟨source,mem,raw⟩ := read.source hit
  have same : canonical g.root source.parsed.name.text t.text = key g u d := by
    simpa only [key,raw.name,origin.name] using eq
  rcases raw.source e seen with direct|⟨p,pm,names,ty,fn,project,member,shape,_⟩
  · obtain ⟨owner,rfl⟩ := one source mem e direct t label same
    exact ⟨by rw [raw.name,origin.name,owner],rfl⟩
  · have name : t = e.name := by simpa [symbols,shape] using label
    have listed : t ∈ symbols p := by simpa [symbols,project,name] using member
    have p_ := (one source mem p pm t listed same).2
    rw [p_,decl] at project
    cases project

/-- A terminal effect annotation in the original source graph. Getter
    declarations carry the member token of their projection group. -/
inductive Annotation (g : ModuleGraph) : String → Option (Array Token) → Prop where
  | procedure (owner : u ∈ g.modules) (mem : d ∈ u.parsed.declarations) (source : d.value = .function fn) :
      Annotation g (key g u d) fn.effects
  | getter (owner : u ∈ g.modules) (mem : d ∈ u.parsed.declarations) (source : d.value = .projection members result)
      (name : t ∈ members) : Annotation g (canonical g.root u.parsed.name.text t.text) none

theorem original (read : Expansion g units provider opts) (term : Forward.Original {g with modules := units} n f) :
    Annotation g n f.effects := by
  obtain ⟨v,hit,d,seen,raw,value,name,eff⟩ := term
  obtain ⟨owner,mem,same⟩ := read.source hit
  have label : key g owner d = n := by
    simpa only [Symbols.function_key,Symbols.root,same.name,key] using name
  rw [←label,eff]
  rcases same.source _ seen with here|⟨p,pm,names,ty,actual,origin,member,shape,empty⟩
  · exact .procedure mem here value
  · cases DeclValue.function.inj (value.symm.trans shape)
    rw [empty]
    exact .getter mem pm origin member

/-- The canonical table and the projection run used by the linker. -/
def Routed (g : ModuleGraph) (provider : Option Provider.Catalog) (opts : Frontend.Options)
    (u : UnitSource) (d : Decl) (fn : FunctionDecl) :=
  ∃ expanded, Expanded g provider opts expanded ∧ Forwarded {g with modules := expanded} u d fn

/-- Each alias has a nonempty, finite chain ending at an authored
    annotation or a generated getter in the original module graph. -/
theorem Routed.terminal (link : Routed graph provider opts u d fn) :
    ∃ expanded pre leaf original, Expanded graph provider opts expanded ∧ Collect {graph with modules := expanded} pre ∧
      Forward.Below pre.all leaf (key graph u d) ∧ (pre.all.get! leaf).decl.value = .function original ∧
      Forward.Terminal original ∧ Forward.Inherits fn original ∧ Annotation graph leaf original.effects := by
  obtain ⟨expanded,read,pre,run,_,⟨alias,t,bs,added,via⟩,_,leaf,target,path,found,end_,contract,authored⟩ := link
  refine ⟨expanded,pre,leaf,target,read,run,?_,found,end_,contract,original read authored⟩
  rcases path with rfl|path
  · cases DeclValue.function.inj (added.symm.trans found)
    exact (end_ _ _ via).elim
  · exact path

end ViveProofs.Effects.Link
