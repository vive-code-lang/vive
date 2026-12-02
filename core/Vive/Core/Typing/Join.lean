-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Rules

/-! A weakening that combines different reads uses slot order for the
    possible parents. Equal inputs retain their exact projection. A strictly
    weaker state has fewer remaining refinements, even in a cyclic graph. -/
namespace Vive.Core.Typing

inductive Merge {α : Type} (rel : α → α → Prop) (a b : α) : Type where
  | ok (c : α) (left : rel a c) (right : rel b c)
      (least : ∀ u, rel a u → rel b u → rel c u)
  | conflict (no : ∀ u, rel a u → rel b u → False)

structure Domain (α : Type) where
  le : α → α → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  rank : α → Nat
  growth : ∀ {x y}, le x y → x = y ∨ rank y < rank x
  merge : ∀ x y, Merge le x y

namespace Domain

theorem antisymm (d : Domain α) (h : d.le a b) (k : d.le b a) : a = b := by
  rcases d.growth h with eq | decrease
  · exact eq
  rcases d.growth k with eq | decrease'
  · exact eq.symm
  omega

end Domain

namespace States

private def collect (n : Nat) (ps : List Nat) : SlotState :=
  match (List.range n).filter ps.contains with
  | [] => .vacant
  | p :: rest => .fromOrigins p rest

private theorem parents_collect :
    (collect n ps).parents = (List.range n).filter ps.contains := by
  unfold collect
  generalize (List.range n).filter ps.contains = xs
  cases xs with
  | nil => rfl
  | cons x rest => cases rest <;> rfl

private theorem mem_collect : i ∈ (collect n ps).parents ↔ i < n ∧ i ∈ ps := by
  simp [parents_collect]

private theorem collect_eq (agree : ∀ i < n, i ∈ ps ↔ i ∈ qs) :
    collect n ps = collect n qs := by
  have eq : (List.range n).filter ps.contains = (List.range n).filter qs.contains :=
    List.filter_congr fun i hi => by simpa using agree i (List.mem_range.mp hi)
  unfold collect
  rw [eq]

private theorem reader_parent (h : reader s) : ∃ i, i ∈ s.parents := by
  cases s with
  | child k _ => exact ⟨k,by simp [SlotState.parents]⟩
  | loan o => cases o <;> simp [SlotState.parents,LoanOrigin.roots]
  | _ => contradiction

private theorem reader_collect (h : i ∈ (collect n ps).parents) : reader (collect n ps) := by
  rw [parents_collect] at h
  unfold collect
  generalize (List.range n).filter ps.contains = xs at *
  cases xs with
  | nil => contradiction
  | cons x rest => cases rest <;> rfl

private def Plain (n : Nat) (s : SlotState) : Prop :=
  reader s ∧ s = collect n s.parents

private instance : Decidable (Plain n s) := by unfold Plain; infer_instance

private theorem plain_collect (h : i ∈ (collect n ps).parents) : Plain n (collect n ps) :=
  ⟨reader_collect h, collect_eq fun _ lt => by simp [mem_collect,lt]⟩

private theorem plain_bound (p : Plain n s) (h : i ∈ s.parents) : i < n := by
  rw [p.2] at h
  exact (mem_collect.mp h).1

/-- The principal order refines the explicit rule by choosing one
    representation for a widened parent set. -/
def Below (slot : Slot) (n : Nat) (a b : SlotState) : Prop :=
  a = b ∨ (forgettable slot ∧ b = .maybeScalar) ∨ (reader a ∧ Plain n b ∧ a.parents ⊆ b.parents)

theorem weakens (h : Below slot n a b) : Weakens slot a b := by
  rcases h with eq | forget | ⟨read,p,sub⟩
  · exact .inl eq
  · exact .inr (.inl forget)
  refine .inr (.inr ⟨read,?_,sub⟩)
  obtain ⟨i,hi⟩ := reader_parent p.1
  rw [p.2,parents_collect] at hi
  rw [p.2]
  unfold collect
  generalize (List.range n).filter b.parents.contains = xs at *
  cases xs with
  | nil => contradiction
  | cons x rest => cases rest <;> rfl

private theorem trans (h : Below slot n a b) (k : Below slot n b c) : Below slot n a c := by
  rcases k with rfl | forget | ⟨r,p,sub⟩
  · exact h
  · exact .inr (.inl forget)
  rcases h with rfl | ⟨_,rfl⟩ | ⟨s,_,sub'⟩
  · exact .inr (.inr ⟨r,p,sub⟩)
  · contradiction
  exact .inr (.inr ⟨s,p,fun _ hi => sub (sub' hi)⟩)

def missing (xs ps : List Nat) : Nat :=
  (xs.filter fun i => !ps.contains i).length

theorem missing_growth (xs : List Nat) (h : ps ⊆ qs) :
    (∀ i ∈ xs, i ∈ ps ↔ i ∈ qs) ∨ missing xs qs < missing xs ps := by
  induction xs with
  | nil => simp
  | cons i xs ih =>
    simp only [List.forall_mem_cons] at *
    have agree : (∀ i ∈ xs, i ∈ ps ↔ i ∈ qs) → missing xs ps = missing xs qs := by
      intro h
      unfold missing
      congr 1
      exact List.filter_congr fun j hj => by simpa using h j hj
    have incl : i ∈ ps → i ∈ qs := fun hit => h hit
    have le : missing xs qs ≤ missing xs ps :=
      ih.elim (fun ok => by simp [agree ok]) Nat.le_of_lt
    by_cases a : i ∈ ps <;> by_cases b : i ∈ qs <;> simp_all [missing]; omega

private def rank (n : Nat) (s : SlotState) : Nat :=
  if s = .maybeScalar then 0 else if Plain n s then 1 + missing (List.range n) s.parents else n + 2

private theorem rank_bound (n : Nat) (a : SlotState) : rank n a ≤ n + 2 := by
  have le := List.length_filter_le (fun i => !a.parents.contains i) (List.range n)
  unfold rank missing
  simp only [List.length_range] at le
  split <;> (try split) <;> omega

private theorem growth (h : Below slot n a b) : a = b ∨ rank n b < rank n a := by
  rcases h with eq | ⟨_,rfl⟩ | ⟨r,p,sub⟩
  · exact .inl eq
  · by_cases eq : a = .maybeScalar
    · exact .inl eq
    right
    simp [rank,eq]
    split <;> omega
  have ra : a ≠ .maybeScalar := by rintro rfl; contradiction
  have rb : b ≠ .maybeScalar := by rintro rfl; have := p.1; contradiction
  by_cases old : Plain n a
  · rcases missing_growth (List.range n) sub with agree | lt
    · exact .inl (old.2.trans ((collect_eq fun i hi => agree i (List.mem_range.mpr hi)).trans p.2.symm))
    · right; simpa [rank,ra,rb,p,old] using lt
  right
  have le := List.length_filter_le (fun i => !b.parents.contains i) (List.range n)
  simp [rank,ra,rb,p,old,missing,List.length_range] at *
  omega

private def BoundedRead (n : Nat) (a : SlotState) : Prop :=
  reader a ∧ ∀ i ∈ a.parents, i < n

private instance : Decidable (BoundedRead n a) := by unfold BoundedRead; infer_instance

private theorem read_target (p : Plain n b) (h : Below slot n a b) :
    BoundedRead n a ∧ a.parents ⊆ b.parents := by
  rcases h with rfl | ⟨_,rfl⟩ | ⟨read,_,sub⟩
  · exact ⟨⟨p.1,fun _ hi => plain_bound p hi⟩,fun _ hi => hi⟩
  · have := p.1; contradiction
  exact ⟨⟨read,fun _ hi => plain_bound p (sub hi)⟩,sub⟩

private theorem upper (diff : a ≠ b) (left : Below slot n a u) (right : Below slot n b u) :
    (forgettable slot ∧ u = .maybeScalar) ∨ Plain n u := by
  rcases left with eq | forget | ⟨_,p,_⟩
  · rcases right with eq' | forget | ⟨_,p,_⟩
    · exact (diff (eq.trans eq'.symm)).elim
    · exact .inl forget
    · exact .inr p
  · exact .inl forget
  · exact .inr p

private def merge (slot : Slot) (n : Nat) (a b : SlotState) : Merge (Below slot n) a b :=
  if eq : a = b then .ok a (.inl rfl) (.inl eq.symm) (fun _ h _ => h)
  else if reads : BoundedRead n a ∧ BoundedRead n b then
    let both := collect n (a.parents ++ b.parents)
    have left : a.parents ⊆ both.parents := fun _ hi =>
      mem_collect.mpr ⟨reads.1.2 _ hi,List.mem_append_left _ hi⟩
    have right : b.parents ⊆ both.parents := fun _ hi =>
      mem_collect.mpr ⟨reads.2.2 _ hi,List.mem_append_right _ hi⟩
    have p : Plain n both := by
      obtain ⟨i,hi⟩ := reader_parent reads.1.1
      exact plain_collect (left hi)
    .ok both (.inr (.inr ⟨reads.1.1,p,left⟩)) (.inr (.inr ⟨reads.2.1,p,right⟩)) (by
      intro u l r
      rcases upper eq l r with f | q
      · exact .inr (.inl f)
      refine .inr (.inr ⟨p.1,q,fun _ hi => ?_⟩)
      exact (List.mem_append.mp (mem_collect.mp hi).2).elim
        (fun hit => (read_target q l).2 hit) (fun hit => (read_target q r).2 hit))
  else
    have onlyForget : ∀ u, Below slot n a u → Below slot n b u → forgettable slot ∧ u = .maybeScalar := by
      intro u l r
      exact (upper eq l r).resolve_right fun p => reads ⟨(read_target p l).1,(read_target p r).1⟩
    if f : forgettable slot then
      .ok .maybeScalar (.inr (.inl ⟨f,rfl⟩)) (.inr (.inl ⟨f,rfl⟩))
        (fun u l r => .inl (onlyForget u l r).2.symm)
    else .conflict fun u l r => f (onlyForget u l r).1

def domain (slot : Slot) (n : Nat) : Domain SlotState :=
  ⟨Below slot n,fun _ => .inl rfl,trans,rank n,growth,merge slot n⟩

theorem bound (slot : Slot) (n : Nat) (s : SlotState) : (domain slot n).rank s ≤ n + 2 := rank_bound n s

end States
end Vive.Core.Typing
