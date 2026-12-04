-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Linked.Slot

/-! A chain can be split at any logical node without forgetting
    its exterior neighbors. Distinct handles keep the two
    resulting segments disjoint. -/
namespace Vive.Core.Reference.Library.Collection

namespace Linked
abbrev ids (xs : List Node) := xs.map Node.id
abbrev distinct (xs : List Node) := (ids xs).Nodup
def disjoint (xs ys : List Node) := ∀ k ∈ ids xs, k ∉ ids ys
theorem disjoint.symm (h : disjoint xs ys) : disjoint ys xs := fun k u v => h k v u
theorem disjoint.nil (xs : List Node) : disjoint [] xs := by intro k h; contradiction
theorem split_unique (xs ys : List Node) : distinct (xs++ys) ↔ distinct xs ∧ distinct ys ∧ disjoint xs ys := by
  simp only [distinct,ids,List.map_append,List.Nodup,List.pairwise_append]
  constructor
  · rintro ⟨x,y,d⟩; exact ⟨x,y,fun k h j => d k h k j rfl⟩
  · rintro ⟨x,y,d⟩; exact ⟨x,y,fun k h j t eq => d k h (eq ▸ t)⟩
theorem middle (h : distinct (l++n::r)) : distinct (l++r) ∧ n.id ∉ ids (l++r) := by
  obtain ⟨p,q,d⟩ := (split_unique l (n::r)).mp h
  obtain ⟨fresh,right⟩ := List.nodup_cons.mp q
  refine ⟨(split_unique l r).mpr ⟨p,right,fun k i j => d k i (List.mem_cons_of_mem _ j)⟩,?_⟩
  simp only [ids,List.map_append,List.mem_append,not_or]; exact ⟨fun x => d _ x (List.mem_cons_self),fresh⟩
theorem attach (h : distinct (l++r)) (fresh : n.id ∉ ids (l++r)) : distinct (l++n::r) := by
  obtain ⟨p,q,d⟩ := (split_unique l r).mp h
  simp only [ids,List.map_append,List.mem_append,not_or] at fresh
  refine (split_unique l _).mpr ⟨p,List.nodup_cons.mpr ⟨fresh.2,q⟩,?_⟩
  intro k i j
  cases List.mem_cons.mp j with
  | inl eq => exact fresh.1 (eq ▸ i)
  | inr m => exact d _ i m
theorem first_mem (h : xs ≠ []) : first xs ∈ ids xs := by cases xs <;> simp_all [ids]
theorem last_mem (h : xs ≠ []) : last xs ∈ ids xs := by
  have := first_mem (xs:=xs.reverse) (by simpa); simpa [last,ids] using this
theorem head_off (d : disjoint xs ys) (nz : first xs≠0) : first xs ∉ ids ys :=
  d _ (first_mem (by intro e; subst xs; contradiction))
theorem tail_off (d : disjoint xs ys) (nz : last xs≠0) : last xs ∉ ids ys :=
  d _ (last_mem (by intro e; subst xs; contradiction))
variable {a : Arena}
theorem Arena.position (h : a.chain p (l++n::r) q) : a.At (last l p) n (first r q) :=
  ((Arena.join l (n::r)).mp h).2.1
theorem Arena.occupied (h : a.chain p xs q) (m : n∈xs) : valid n.id ∧ Resident a n := by
  obtain ⟨l,r,e⟩ := List.mem_iff_append.mp m
  rw [e] at h; exact ⟨(position h).valid,(position h).item⟩
theorem Arena.nonzero (h : a.chain p xs q) : 0 ∉ ids xs := by
  intro has
  obtain ⟨n,m,eq⟩ := List.mem_map.mp has
  exact (occupied h m).1.1 eq
theorem first_iff (h : a.chain p xs q) : first xs=0 ↔ xs=[] :=
  ⟨fun z => Classical.byContradiction (fun bad => Arena.nonzero h (z ▸ first_mem bad)),fun e => by rw [e]; rfl⟩
theorem last_iff (h : a.chain p xs q) : last xs=0 ↔ xs=[] :=
  ⟨fun z => Classical.byContradiction (fun bad => Arena.nonzero h (z ▸ last_mem bad)),fun e => by rw [e]; rfl⟩
theorem back_append (xs ys : List Node) (d : Link) : last (xs++ys) d=last ys (last xs d) := by simp [last]
theorem at_head (h : a.chain p xs q) (g : first xs≠0) :
    a.near (first xs) true=some p := by cases xs <;> first | contradiction | exact h.1.before
theorem at_tail (h : a.chain p xs q) (g : last xs≠0) :
    a.near (last xs) false=some q := by
  obtain ⟨n,ns,e⟩ := List.exists_cons_of_ne_nil (show xs.reverse≠[] by simp; intro eq; subst xs; contradiction)
  have shape : xs=ns.reverse++[n] := by rw [←List.reverse_reverse xs,e,List.reverse_cons]
  rw [shape] at h ⊢; rw [end_snoc]
  exact ((Arena.end_iff _ _).mp h).2.after
theorem Arena.copy {a' : Arena} (h : a.chain p xs q) (keep : ∀ n∈xs, ∀ p q, a.At p n q → a'.At p n q) : a'.chain p xs q := by
  induction xs generalizing p with
  | nil => exact True.intro
  | cons n ns ih =>
    exact ⟨keep n (by simp) _ _ h.1,ih h.2 (fun n m => keep n (List.mem_cons_of_mem _ m))⟩
end Linked

end Vive.Core.Reference.Library.Collection
