-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.WordFacts.Physical.Landing
import ViveProofs.Optimization.WordFacts.Physical.Edge

namespace ViveProofs.Optimization.WordFacts.Physical
open Vive.Core SSA SSA.WordFacts

open Reference (Slots)

abbrev quiet (c : Context) (pc : Nat) (exit : Exit) (v : SSA.Value) :=
  sitePredicate c pc v = none ∧ edgePredicate c.p (.from pc exit) v = none

theorem fresh (q : quiet c pc exit v) (origin : Origin c v x) : Supplied c (.from pc exit) v x :=
  ⟨origin,q.1.symm ▸ unrestricted,q.2.symm ▸ unrestricted⟩

private theorem observed {site : Site} (h : ∀ y, Has s (site.homeOf key) y → x = y) (read_ : ReadsAt site s w y) : Observes key x w y := by
  cases w with
  | literal n => exact Except.ok.inj read_
  | load _ => trivial
  | use _ =>
    intro eq
    rw [eq] at read_
    exact h _ read_

theorem measured {c : Context} {pc : Nat} (tx : Transfer plan c.p.graph.sites[pc]! exit s t) (h : ∀ y, Has s (c.p.graph.sites[pc]!.homeOf key) y → x = y) :
    Satisfies (edgePredicate c.p (.from pc exit) key) x := by
  unfold edgePredicate
  dsimp only
  split
  · rename_i cmp a b y n site
    obtain ⟨_,_,_,raw,passed,_⟩ := tx.primitive _ _ _ site rfl
    obtain ⟨_,l,r,left,right,ob⟩ := Range.cmp_values raw
    rw [←passed,ob]
    exact predicate_sound _ (IR.Cmp.edge_sound cmp l r) (observed h left) (observed h right)
  · exact unrestricted

abbrev aligned (c : Context) (pc : Nat) (exit : Exit) (v : SSA.Value) (i : Nat) :=
  edgePredicate c.p (.from pc exit) v = none ∨ i = c.p.graph.sites[pc]!.homeOf v

def sources (c : Context) (pc : Nat) (exit : Exit) (v : SSA.Value) (i : Nat) : List Need :=
  .value pc i v :: if aligned c pc exit v i then [] else [.equal pc (.reg i) (.reg (c.p.graph.sites[pc]!.homeOf v))]

theorem carried {c : Context} {pc : Nat} (tx : Transfer plan c.p.graph.sites[pc]! exit s t)
    (prior : Present c pc s (sources c pc exit key i)) (here : Has s i x) : Supplied c (.from pc exit) key x := by
  have a : At c pc key x := prior _ (.head _) rfl x here
  refine ⟨a.1,a.2,?_⟩
  unfold sources at prior
  split at prior
  · rename_i pair
    rcases pair with no | rfl
    · rw [no]; exact unrestricted
    · exact measured tx (fun _ => Same.self _ _ _ _ here)
  · have same : Same s (.reg i) (.reg (c.p.graph.sites[pc]!.homeOf key)) := prior _ (.tail _ (.head _)) rfl
    exact measured tx (fun _ => same _ _ here)

end ViveProofs.Optimization.WordFacts.Physical
