-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Effects.Api.Edits.Routes.Mapping

/-! Every physical forwarding resolution yields a finite
    derivation of the same signature from original source
    declarations. Each hop elides its own bound parameters. -/
namespace ViveProofs.Effects.Api.Edits.Routes
open Vive.Surface
open Vive.Surface.Resolve

theorem selected (names : Link.Directory.Distinct g) (q : (Names.collect g).qualifiedTypes) (build : Link.Collect g pre)
    (val : (pre.all.get! n).decl.value = .function f) : Item g n (resolved f) := by
  obtain ⟨u,mem,d,here,orig,fn,label,read,_⟩ := Forward.chosen q build val
  rw [Symbols.function_key,Symbols.root] at label
  exact ⟨u,mem,d,here,orig,fn,label,mapped names mem q fn read val⟩

theorem chain (names : Link.Directory.Distinct g) (q : (Names.collect g).qualifiedTypes) (build : Link.Collect g pre)
    (cert : Forward.Resolves .derived pre.all n out) : Walk g n (form out) := by
  induction cert with
  | direct val term =>
    have origin := selected names q build val
    rw [final_ term] at origin
    exact .terminal origin
  | next val dest _ made ih =>
    rw [elided made]
    have origin := selected names q build val
    simp only [resolved,dest] at origin
    exact .forward origin ih

theorem traced (ids : Link.Directory.Distinct g) (mem : u ∈ g.modules) (row : d ∈ u.parsed.declarations)
    (source : d.value = .function f) (site : Link.Origin g u d f fn) :
    Walk g (Link.key g u d) (form fn) := by
  by_cases fw : Symbols.forwarding f
  · obtain ⟨pre,build,_,_,proof,_⟩ := site.chain fw
    obtain ⟨_,slot,_,uses⟩ := Link.collected build u mem d row
    obtain ⟨_,_,_,_,isFn,_,_,after,_⟩ := Symbols.header mem source slot
    exact chain ids (uses _ isFn (after.symm ▸ fw)).1 build proof
  have term := (Symbols.terminal f).mpr fw
  obtain ⟨_,read,found⟩ := site.renamed term
  obtain ⟨_,val,eq,_⟩ := Link.Directory.renamed ids mem source read
  cases DeclValue.function.inj (val.symm.trans found)
  rw [eq]
  exact .terminal ⟨u,mem,d,row,f,source,rfl,declared term⟩

end ViveProofs.Effects.Api.Edits.Routes
