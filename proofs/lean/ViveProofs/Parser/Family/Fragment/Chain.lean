-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Parser.Family.Fragment.Track
import ViveProofs.Parser.Family.Fragment.Series

/-! Follow the source rows selected by a tree address. Every
    edge identifies a fresh call, the exact authored body index
    and its rendered value. The enclosing path records each
    fragment name and the source line that invoked it. -/
namespace ViveProofs.Parser.Family
open Vive.Surface.Frame (ExpandedRow DeclarationFamilies)
open Vive.Surface.Frame.DeclarationFamily (Use application)
open Vive.Surface.Frame.FamilyFragment
open Vive.Core.Result (bind_ok)

namespace Fragment

def Hop.ordinal (x : Hop) := x.index - (initializers x.use x.caller).length

def Hop.slot (x : Hop) := x.child.origin.number - x.use.family.firstLine

def issuedRow (a : Active) (r : ExpandedRow) :=
  {r with origin := {r.origin with boundary := .fragment a.root a.parents}}

def Issued (a : Active) (hop : Hop) :=
  (initializers hop.use hop.caller)[hop.index]? = some hop.child ∨
    (initializers hop.use hop.caller)[hop.index]? = none ∧ hop.slot < hop.use.family.body.size ∧
    ∃ raw edits, Assigned hop.use (indentation hop.caller) hop.ordinal hop.slot raw ∧
      Adapted (issuedRow a raw) hop.child edits

structure Edge (path : String) (fs : Context) (active : Active) (hop : Hop) : Prop where
  invoked : Invokes hop.caller
  use : Call path fs hop.caller active hop.use
  row : Issued (active.enter hop.caller hop.use) hop

inductive Chain (path : String) (fs : Context) :
    Active → ExpandedRow → List Hop → ExpandedRow → Prop
  | nil : Chain path fs a r [] r
  | next (edge : Edge path fs a h) (rest : Chain path fs (a.enter h.caller h.use) h.child hs r) :
      Chain path fs a h.caller (h::hs) r

/-- A forest may mix statement and catalog roots. Follow each exact
    selected row after the preparation appropriate to its root. -/
inductive SelectedRows (path : String) (fs : Context) :
    Active → ExpandedRow → List Hop → ExpandedRow → Prop
  | nil : SelectedRows path fs a r [] r
  | next {j : Nat} (ready : Ready path fs parent a u kids)
      (hit : (under (a.enter parent u) kids)[j]? = some (child,b))
      (tail : SelectedRows path fs b child hs r) :
      SelectedRows path fs a parent (⟨parent,u,j,child⟩::hs) r

private theorem enter {j : Nat} (ready : Ready path fs parent a u kids)
    (hit : (under (a.enter parent u) kids)[j]? = some (child,b))
    (tail : Chain path fs b child hs r) :
    Chain path fs a parent (⟨parent,u,j,child⟩::hs) r := by
  simp only [under,List.getElem?_map,Option.map_eq_some'] at hit
  obtain ⟨_,at_,eq⟩ := hit
  cases eq
  refine Chain.next (h:=⟨parent,u,j,_⟩) ⟨ready.1,ready.2.1,?_⟩ tail
  obtain ⟨rows,kids,rfl⟩ := ready.2.2
  by_cases before : j < (initializers u parent).length
  · left
    rw [List.getElem?_append_left before] at at_
    exact at_
  · right
    have live := Nat.le_of_not_gt before
    rw [List.getElem?_append_right live] at at_
    obtain ⟨raw,edits,pos,change,_⟩ := (adapted_rows _ _).member at_
    simp only [Active.enter,issuedRows,List.getElem?_map,Option.map_eq_some'] at pos
    obtain ⟨original,hit,rfl⟩ := pos
    obtain ⟨slot,lt,row⟩ := kids.member hit
    refine ⟨List.getElem?_eq_none live,?_⟩
    simp only [Hop.slot,Hop.ordinal,change.origin.2.1,row.origin.2,Nat.add_sub_cancel_left]
    exact ⟨lt,original,edits,row,change⟩

theorem SelectedRows.statements (h : SelectedRows path fs a p hs r) :
    Chain path fs a p hs r := by
  induction h with
  | nil => exact .nil
  | next ready hit tail ih => exact enter ready hit ih

theorem Forest.chain (h : Forest path fs ps ts) (at_ : Track ts k j p hs r) :
    ∃ a, ps[j]? = some (p,a) ∧ SelectedRows path fs a p hs r := by
  induction at_ generalizing ps with
  | leaf =>
    cases h
    exact ⟨_,rfl,.nil⟩
  | branch sub ih =>
    cases h with
    | branch use children _ =>
      obtain ⟨_,hit,chain⟩ := ih children
      exact ⟨_,rfl,.next use hit chain⟩
  | later _ ih =>
    cases h with
    | leaf _ rest | branch _ _ rest => exact ih rest

theorem Series.chain (h : Series path fs m n rs ts) (at_ : Track ts k j p hs r) :
    rs[j]? = some p ∧ Chain path fs (activeAt fs (n+j)) p hs r := by
  induction at_ generalizing n rs with
  | leaf =>
    cases h with | next root _ => cases root; exact ⟨rfl,.nil⟩
  | branch sub _ =>
    cases h with
    | next root _ =>
      cases root with
      | branch _ use kids =>
        obtain ⟨_,hit,chain⟩ := kids.chain sub
        exact ⟨rfl,(SelectedRows.next use hit chain).statements⟩
  | later _ ih =>
    cases h with | next _ tail => simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using ih tail

def identities (hs : List Hop) := hs.map (·.use.family.definitionId)
def sites (hs : List Hop) := hs.map fun h => (h.use.family.definitionId,h.caller.origin.number)

def descend (a : Active) (hs : List Hop) := hs.foldl (fun state h => state.enter h.caller h.use) a

@[simp] theorem descend_parents (a : Active) (hs : List Hop) :
    (descend a hs).parents = (sites hs).reverse ++ a.parents := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih =>
    change (descend (a.enter h.caller h.use) hs).parents = _
    rw [ih]
    simp [sites,Active.enter]

theorem Chain.item (h : Chain path fs a p hs r) (eq : hs = left ++ e :: right) :
    Edge path fs (descend a left) e := by
  induction left generalizing hs a p with
  | nil =>
    subst hs
    cases h with | next edge _ => exact edge
  | cons first xs ih =>
    subst hs
    cases h with | next _ tail => exact ih tail rfl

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

theorem Chain.bound (h : Chain path fs a p hs r) : hs.length ≤ (candidateKeys fs.families).length := by
  have max_ : (available fs a).length ≤ (candidateKeys fs.families).length := List.length_filter_le ..
  simpa using Nat.le_trans h.depth max_

/-- A chain that reaches an assembly fragment began at an assembly call. -/
theorem Chain.assembly (h : Chain path fs a p hs r) :
    ∀ x ∈ hs, x.use.family.assembly → a.assembly := by
  induction h with
  | nil => simp
  | @next a x hs _ edge _ ih =>
    intro y mem native
    rcases List.mem_cons.mp mem with rfl|tail
    · exact edge.use.2.2 native
    · exact ih _ tail native

theorem Chain.distinct (h : Chain path fs a p hs r) : (identities hs).Nodup ∧ ∀ n ∈ identities hs, n ∉ a.parents.map Prod.fst := by
  induction h with
  | nil => simp [identities]
  | @next a x hs _ edge _ ih =>
    change (x.use.family.definitionId :: identities hs).Nodup ∧ ∀ n ∈ x.use.family.definitionId :: identities hs, n ∉ a.parents.map Prod.fst
    have fresh := edge.use.2.1
    refine ⟨List.nodup_cons.mpr ⟨?_,ih.1⟩,?_⟩
    · exact fun m => ih.2 _ m (.head _)
    · intro n m
      rcases List.mem_cons.mp m with rfl|tail
      · exact fresh
      · exact fun old => ih.2 n tail (.tail _ old)

end Fragment

end ViveProofs.Parser.Family
