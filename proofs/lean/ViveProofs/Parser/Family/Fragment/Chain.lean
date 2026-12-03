-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Track
import ViveProofs.Parser.Family.Fragment.Series

/-! Follow the source rows selected by a tree address. Every
    edge identifies a fresh call, the exact authored body index
    and its rendered value. The accumulated names are the
    enclosing lexical path at that edge. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

structure Edge (path : String) (fs : DeclarationFamilies) (active : List String) (hop : Hop) : Prop where
  invoked : Invokes hop.caller
  use : Call path fs hop.caller active hop.use
  live : hop.index < hop.use.family.body.size
  row : Output.NamedRow hop.use (indentation hop.caller) hop.index hop.child

inductive Chain (path : String) (fs : DeclarationFamilies) :
    List String → ExpandedRow → List Hop → ExpandedRow → Prop
  | nil : Chain path fs a r [] r
  | next (edge : Edge path fs a h) (rest : Chain path fs (h.use.name::a) h.child hs r) :
      Chain path fs a h.caller (h::hs) r

private theorem enter {j : Nat} (ready : Ready path fs parent a u kids)
    (hit : (under (u.name::a) kids)[j]? = some (child,b)) (tail : Chain path fs b child hs r) :
    Chain path fs a parent (⟨parent,u,j,child⟩::hs) r := by
  simp only [under,List.getElem?_map,Option.map_eq_some'] at hit
  obtain ⟨_,at_,eq⟩ := hit
  cases eq
  obtain ⟨live,row⟩ := ready.2.2.member at_
  rw [Nat.zero_add] at row
  exact Chain.next (h:=⟨parent,u,j,_⟩) ⟨ready.1,ready.2.1,live,row⟩ tail

theorem Forest.chain (h : Forest path fs ps ts) (at_ : Track ts k j p hs r) :
    ∃ a, ps[j]? = some (p,a) ∧ Chain path fs a p hs r := by
  induction at_ generalizing ps with
  | leaf =>
    cases h
    exact ⟨_,rfl,.nil⟩
  | branch sub ih =>
    cases h with
    | branch use children _ =>
      obtain ⟨_,hit,chain⟩ := ih children
      exact ⟨_,rfl,enter use hit chain⟩
  | later _ ih =>
    cases h with
    | leaf _ rest | branch _ _ rest => exact ih rest

theorem Series.chain (h : Series path fs m n rs ts) (at_ : Track ts k j p hs r) :
    rs[j]? = some p ∧ Chain path fs [] p hs r := by
  induction at_ generalizing n rs with
  | leaf =>
    cases h with | next root _ => cases root; exact ⟨rfl,.nil⟩
  | branch sub _ =>
    cases h with
    | next root _ =>
      cases root with
      | branch _ use kids =>
        obtain ⟨_,hit,chain⟩ := kids.chain sub
        exact ⟨rfl,enter use hit chain⟩
  | later _ ih => cases h with | next _ tail => exact ih tail

def names (hs : List Hop) := hs.map (·.use.name)

theorem Chain.item (h : Chain path fs a p hs r) (eq : hs = left ++ e :: right) :
    Edge path fs ((names left).reverse ++ a) e := by
  induction left generalizing hs a p with
  | nil =>
    subst hs
    cases h with | next edge _ => exact edge
  | cons first xs ih =>
    subst hs
    cases h with
    | next _ tail => simpa [names] using ih tail rfl

theorem Chain.finish (h : Chain path fs a p hs r) : r = (hs.getLast?.map Hop.child).getD p := by
  induction h with
  | nil => rfl
  | @next a h hs r _ _ ih => cases hs with
    | nil => exact ih
    | cons q qs =>
      rw [ih]
      simp
      cases eq : (q::qs).getLast? with
      | none => simp at eq
      | some _ => rfl

theorem Chain.depth (h : Chain path fs a p hs r) : hs.length ≤ (available fs a).length := by
  induction h with
  | nil => exact Nat.zero_le _
  | next edge _ ih => exact (Nat.lt_of_le_of_lt ih edge.use.smaller)

theorem Chain.bound (h : Chain path fs a p hs r) : hs.length ≤ fs.size := by
  have max_ : (available fs a).length ≤ fs.keys.length := List.length_filter_le ..
  simpa using Nat.le_trans h.depth max_

theorem Chain.distinct (h : Chain path fs a p hs r) : (names hs).Nodup ∧ ∀ n ∈ names hs, n ∉ a := by
  induction h with
  | nil => simp [names]
  | @next a x hs _ edge _ ih =>
    change (x.use.name :: names hs).Nodup ∧ ∀ n ∈ x.use.name :: names hs, n ∉ a
    have fresh := edge.use.2
    refine ⟨List.nodup_cons.mpr ⟨?_,ih.1⟩,?_⟩
    · exact fun m => ih.2 _ m (.head _)
    · intro n m
      rcases List.mem_cons.mp m with rfl|tail
      · exact fresh
      · exact fun old => ih.2 n tail (.tail _ old)

end Fragment

end ViveProofs.Parser.Family
