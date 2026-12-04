-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Forwarding

/-! A visible binding edge in a linked unit comes from a renamed declaration in the same original module. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Vive.Surface.Resolve (Names collectForwards materialize replace)
open ViveProofs.Effects
open Link (Collect)

def Aliases (g : ModuleGraph) := ∀ u ∈ g.modules, ∀ d ∈ u.parsed.declarations, Admissible d

private theorem alias {g : ModuleGraph} {key : String} (valid : Aliases g) (q : (Names.collect g).qualifiedTypes)
    (first : Collect g pre) (done_ : collectForwards pre.all pre.forwards = .ok state)
    (hit : state.resolved[key]? = some f) : Muted f := by
  have issued := (Forward.valid done_).1 _ _ hit
  cases issued with
  | direct found terminal =>
    obtain ⟨_,t,bs,val,route⟩ := Forward.stored_alias done_ (show key ∈ state.resolved by simpa using (show (state.resolved[key]?).isSome by simp [hit]))
    cases DeclValue.function.inj (val.symm.trans found)
    exact (terminal t bs route).elim
  | next found route _ made =>
    obtain ⟨u,member,d,decl,_,_,_,read,_⟩ := Forward.chosen q first found
    exact forward made (rename_admissible read (valid u member d decl) _ _ _ found route)

private theorem forward_edge {g : ModuleGraph} (valid : Aliases g) (q : (Names.collect g).qualifiedTypes)
    (first : Collect g pre) (done_ : collectForwards pre.all pre.forwards = .ok state)
    (edge : Edge (replace g.root owner_ state d) k t) : Edge d k t := by
  cases hit : state.resolved[d.name.text]? with
  | none => simpa only [Edge,Link.same_name,Link.unreplaced hit] using edge
  | some fn =>
    obtain ⟨pos,_,_,val,source⟩ := edge
    cases DeclValue.function.inj ((Forward.replaces hit).symm.trans val)
    exact (pos (alias valid q first done_ hit k t source)).elim

def SourceAt (g : ModuleGraph) (path : String) (site : Site) (k : Key) (t : Token) :=
  ∃ u ∈ g.modules, u.label = path ∧ ∃ d ∈ u.parsed.declarations, d.name.toSite = site ∧ Edge d k t

private theorem collected (ok : Collect g pre) (unit : m ∈ pre.linked.units) (decl : d ∈ m.2.declarations)
    (src : Edge d k t) : SourceAt g m.1 d.name.toSite k t := by
  obtain ⟨u,mem,r,seen,path,_,rename⟩ := ok.source unit decl
  exact ⟨u,mem,path.symm,r,seen,rename_edge rename src⟩

theorem linked (valid : Aliases g) (run : linkGraph g library = .ok out) (unit : m ∈ out.units)
    (decl : d ∈ m.2.declarations) (edge : Edge d k t) : SourceAt g m.1 d.name.toSite k t := by
  cases q : (Names.collect g).qualifiedTypes with
  | false =>
    obtain ⟨_,first,rfl⟩ := Link.unqualified run q
    exact collected first unit decl edge
  | true =>
    obtain ⟨pre,state,first,done_,rfl⟩ := Forward.member run q
    unfold materialize at unit
    dsimp only at unit
    obtain ⟨⟨path,original⟩,here,rfl⟩ := Array.mem_map.mp unit
    dsimp only at decl
    obtain ⟨_,mem,rfl⟩ := Array.mem_map.mp decl
    rw [Link.same_name]
    exact collected (m := (path,original)) first here mem (forward_edge valid q first done_ edge)

end ViveProofs.Inference.Origins
