-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Loans.Parents
import Vive.Core.Loans.Search

/-! Exact detection of covered loan origins, including cycles and joins. -/
namespace Vive.Core

open BorrowPath (follows)

private theorem follows_sound {goal : Nat → Prop} (hit : follows via done slots source fuel)
    (root : ∀ i, done i → goal i)
    (projection : ∀ i p field, via i → slots[i]? = some (.borrowed p field) → goal p → goal i) :
    goal source := by
  induction fuel generalizing source with
  | zero => exact root _ (by simpa [follows] using hit)
  | succ fuel ih =>
    rw [follows, Bool.or_eq_true] at hit
    rcases hit with hit | hit
    · exact root _ hit
    split at hit
    · rename_i p field edge
      obtain ⟨step,reached⟩ := Bool.and_eq_true_iff.mp hit
      exact projection _ _ _ step edge (ih reached)
    · contradiction

theorem BorrowPath.reaches_sound {slots : Array SlotState} {root source fuel : Nat}
    (h : reaches slots root source fuel = true) : root = source ∨ BorrowPath slots root source := by
  refine follows_sound (goal := fun i => root = i ∨ BorrowPath slots root i) h ?_ ?_
  · exact fun _ same => .inl (eq_of_beq same)
  · intro i p field _ edge prev
    rcases prev with rfl | path
    · exact .inr (.direct edge)
    · exact .inr (path.extend edge)

namespace CoveredBy

open Search

private theorem enabled_sound (valid : ∀ i ∈ known, CoveredBy via f roots i)
    (yes : enabled via f known i = true) : CoveredBy via f roots i := by
  unfold enabled at yes
  obtain ⟨yes,loan⟩ := Bool.and_eq_true_iff.mp yes
  unfold parentsOf at yes
  split at yes
  · next p _ h => exact .projection loan h (valid p (by simpa using yes))
  · next a b rest h =>
    exact .choices loan h (fun p hp => valid p (by simpa using List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 p hp))
  · contradiction

private theorem linked (hit : (a,b) ∈ es) : b ∈ (links es).getD a [] := by
  induction es with
  | nil => simp at hit
  | cons hd tl ih =>
    obtain ⟨x,y⟩ := hd
    rcases List.mem_cons.mp hit with eq | more
    · cases eq; simp [links]
    · by_cases h : x = a <;> simp_all [links,Std.HashMap.getD_insert]

private theorem walk_exact (valid : ∀ i ∈ known, CoveredBy via frame roots i)
    (base : ∀ i ∈ roots, i ∈ known)
    (due : ∀ i, enabled via frame known i → i ∈ known ∨ i ∈ todo)
    (users : ∀ i j, i ∈ parentsOf frame j → i ∈ known ∨ j ∈ idx.getD i []) :
    walk via frame target idx todo known = true ↔ CoveredBy via frame roots target := by
  fun_induction walk via frame target idx todo known with
  | case1 idx todo known hit =>
    rw [walk.eq_def,if_pos hit]
    exact ⟨fun _ => valid _ (by simpa using hit),fun _ => rfl⟩
  | case2 idx known miss =>
    rw [walk,if_neg miss]
    have all (i) (ok : CoveredBy via frame roots i) : i ∈ known := by
      induction ok with
      | named h => exact base _ h
      | projection loan edge _ prev =>
        simpa using due _ (by simpa [enabled,parentsOf,edge,loan] using prev)
      | choices loan edge _ prev =>
        simpa using due _ (by simpa [enabled,parentsOf,edge,loan,List.all_eq_true] using prev)
    exact ⟨(fun h => by cases h),fun h => False.elim (miss (by simpa using all _ h))⟩
  | case3 idx known miss i rest accept pending ih =>
    dsimp [pending] at ih
    rw [walk,if_neg miss]
    simp only [accept,if_true]
    apply ih
    · intro j h
      rcases Std.HashSet.mem_insert.mp h with same | h
      · rw [← eq_of_beq same]; exact enabled_sound valid (Bool.and_eq_true_iff.mp accept).2
      · exact valid _ h
    · intro j h; simp [base j h]
    · intro j ready
      by_cases old : enabled via frame known j = true
      · rcases due _ old with done | queued
        · exact .inl (by simp [done])
        · rcases List.mem_cons.mp queued with rfl | later
          · exact .inl (by simp)
          · exact .inr (by simp [later])
      · have used : i ∈ parentsOf frame j := by
          apply Decidable.byContradiction
          intro unrelated
          apply old
          obtain ⟨parents,loan⟩ := Bool.and_eq_true_iff.mp ready
          obtain ⟨nonempty,marked⟩ := Bool.and_eq_true_iff.mp parents
          refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨nonempty,List.all_eq_true.mpr ?_⟩,loan⟩
          intro k hk
          have dk : i ≠ k := by rintro rfl; contradiction
          simpa [dk] using List.all_eq_true.mp marked _ hk
        rcases users _ _ used with done | later
        · simp [Std.HashSet.mem_iff_contains.mp done] at accept
        · exact .inr (by simp [later])
    · intro a b edge
      by_cases same : i = a
      · exact .inl (by simp [same])
      · simpa [same,Std.HashMap.getD_erase] using users _ _ edge
  | case4 idx known miss i rest skip ih =>
    rw [walk,if_neg miss]
    simp only [skip,if_false]
    apply ih valid base ?_ users
    intro j ready
    rcases due _ ready with done | queued
    · exact .inl done
    · rcases List.mem_cons.mp queued with rfl | later
      · exact .inl (by simpa [ready] using skip)
      · exact .inr later

private theorem listed (h : i ∈ parentsOf frame j) : j ∈ (indexUsers frame).getD i [] := by
  have bound : j < frame.size := by
    by_cases ok : j < frame.size
    · exact ok
    · simp [parentsOf,Array.getElem?_eq_none (Nat.le_of_not_gt ok)] at h
  exact linked (List.mem_flatMap.mpr ⟨_,List.mem_range.mpr bound,List.mem_map_of_mem h⟩)

theorem check_iff : check via frame roots source = true ↔ CoveredBy via frame roots source := by
  let known := Std.HashSet.ofList roots
  have base : ∀ i, i ∈ known ↔ i ∈ roots := by
    simp [known,Std.HashSet.mem_iff_contains,Std.HashSet.contains_ofList]
  have valid : ∀ i ∈ known, CoveredBy via frame roots i := fun i h => .named ((base i).mp h)
  unfold check
  dsimp
  split
  · next hit => exact ⟨fun _ => .named (by simpa using hit),fun _ => rfl⟩
  split
  · next hit =>
      have covered := follows_sound (goal := CoveredBy via frame roots) hit
        (fun _ => enabled_sound valid) (fun _ _ _ => .projection)
      exact ⟨fun _ => covered,fun _ => rfl⟩
  apply walk_exact valid (fun i => (base i).mpr) _ (fun _ _ h => .inr (listed h))
  intro i ready
  obtain ⟨nonempty,all⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ready).1
  cases ps : parentsOf frame i with
  | nil => simp [ps] at nonempty
  | cons p rest =>
    have mem : p ∈ parentsOf frame i := by simp [ps]
    have seen := Std.HashSet.mem_iff_contains.mpr (List.all_eq_true.mp all p mem)
    exact .inr (List.mem_flatMap.mpr ⟨p,(base _).mp seen,listed mem⟩)

theorem check_sound (ok : check via slots roots source = true) : CoveredBy via slots roots source :=
  check_iff.mp ok

instance : Decidable (CoveredBy via frame roots source) :=
  decidable_of_iff _ check_iff

theorem accepts_sound (ok : accepts via slots roots source = true) : CoveredBy via slots roots source :=
  check_sound ok

end CoveredBy

end Vive.Core
