-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Json.Tree

/-! The rotations preserve the in-order sequence. Insertion replaces
    exactly the entry with the requested key, preserving the order
    and values of every other entry. -/
namespace ViveProofs.Json.Tree
open Lean (RBNode)
open Lean.RBNode

private theorem rotate_left (a b : Tree α) (k v) :
    entries (balance1 a k v b) = entries a ++ (k,v) :: entries b := by
  unfold balance1; split <;> simp [entries]

private theorem rotate_right (a b : Tree α) (k v) :
    entries (balance2 a k v b) = entries a ++ (k,v) :: entries b := by
  unfold balance2; split <;> simp [entries]

private theorem paint (t : Tree α) : entries t.setBlack = entries t := by cases t <;> rfl

structure Update (k : String) (v : α) (old new : List (Entry α)) : Prop where
  sorted : Ordered new
  member : ∀ e, e ∈ new ↔ e = (k,v) ∨ e.1 ≠ k ∧ e ∈ old

private theorem Update.left (h : Update k v xs ys) (ok : Ordered (xs ++ rest)) (after_ : Later k rest) :
    Update k v (xs ++ rest) (ys ++ rest) := by
  obtain ⟨_,right,sep⟩ := List.pairwise_append.mp ok
  constructor
  · refine List.pairwise_append.mpr ⟨h.sorted,right,?_⟩
    intro x mem b hit
    rcases (h.member _).mp mem with rfl|⟨_,m⟩
    · exact after_ _ hit
    · exact sep _ m _ hit
  intro e
  by_cases eq : e.1 = k
  · have no : e ∉ rest := fun mem => (after_ _ mem).ne eq.symm
    simp [eq,no,h.member]
  · simp [eq,h.member,or_assoc]

private theorem Update.right (h : Update k v xs ys) (ok : Ordered (rest ++ xs)) (before_ : Earlier rest k) :
    Update k v (rest ++ xs) (rest ++ ys) := by
  obtain ⟨left,_,sep⟩ := List.pairwise_append.mp ok
  constructor
  · refine List.pairwise_append.mpr ⟨left,h.sorted,?_⟩
    intro x mem b hit
    rcases (h.member _).mp hit with rfl|⟨_,m⟩
    · exact before_ _ mem
    · exact sep _ mem _ m
  intro e
  by_cases eq : e.1 = k
  · have no : e ∉ rest := fun mem => (before_ _ mem).ne eq
    simp [eq,no,h.member]
  · simp [eq,h.member,or_left_comm]

private theorem replacement (k : String) (x y : α) : Update k y [(k,x)] [(k,y)] := by
  constructor
  · simp [Ordered]
  intro e
  simp only [List.mem_singleton]
  exact ⟨Or.inl,fun h => h.resolve_right (fun ⟨apart,eq⟩ => apart (congrArg Prod.fst eq))⟩

private theorem inserted (t : Tree α) (ok : Valid t) (key value) :
    Update key value (entries t) (entries (t.ins compare key value)) := by
  induction t with
  | leaf => constructor <;> simp [ins,entries,Ordered]
  | node c l n v r ia ib =>
    change Ordered (entries l ++ (n,v) :: entries r) at ok
    obtain ⟨a,b,left,right⟩ := branch ok
    cases cmp : compare key n with
    | lt =>
      have add := (ia a).left ok (right_of cmp right)
      cases c <;> simpa [ins,entries,cmp,rotate_left] using add
    | gt =>
      have src : Ordered ((entries l ++ [(n,v)]) ++ entries r) := by simpa using ok
      have add := (ib b).right src (left_of left (reverse cmp))
      cases c <;> simpa [ins,entries,cmp,rotate_right] using add
    | eq =>
      cases Std.LawfulEqCmp.eq_of_compare cmp
      have src : Ordered ([(key,v)] ++ entries r) := (List.pairwise_append.mp ok).2.1
      have rep := ((replacement key v value).left src right).right ok left
      cases c <;> simpa [ins,cmp,entries] using rep

theorem insertion (ok : Valid t) (k v) : Update k v (entries t) (entries (t.insert compare k v)) := by
  unfold RBNode.insert
  split <;> simpa only [paint] using inserted t ok k v

theorem Valid.insert (ok : Valid t) (k v) : Valid (t.insert compare k v) := (insertion ok k v).sorted

theorem find_insert (ok : Valid t) (k v n) :
    (t.insert compare k v).find compare n = if n = k then some v else t.find compare n := by
  apply Option.ext
  intro w
  change _ = some w ↔ _ = some w
  rw [find_iff _ (ok.insert k v),(insertion ok k v).member]
  split <;> simp_all [find_iff t ok,eq_comm]

end ViveProofs.Json.Tree
