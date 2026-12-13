-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Ordinals
import ViveProofs.Lists

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token Site)

theorem perm_of_subset {xs ys : List α} (distinct : xs.Nodup) (sub : xs ⊆ ys)
    (size : xs.length = ys.length) : xs.Perm ys :=
  Lists.perm_of_bounded_subset distinct sub (Nat.le_of_eq size.symm)

private theorem fold_bounds {ys : List Nat} (a : Nat) (mem : j ∈ a :: ys) :
    ys.foldl min a ≤ j ∧ j ≤ ys.foldl max a := by
  induction ys generalizing a j with
  | nil => simp_all
  | cons y ys ih =>
    simp only [List.mem_cons] at mem
    simp only [List.foldl_cons]
    rcases mem with rfl | rfl | later
    · exact ⟨Nat.le_trans (ih _ (List.mem_cons_self ..)).1 (Nat.min_le_left ..),
             Nat.le_trans (Nat.le_max_left ..) (ih _ (List.mem_cons_self ..)).2⟩
    · exact ⟨Nat.le_trans (ih _ (List.mem_cons_self ..)).1 (Nat.min_le_right ..),
             Nat.le_trans (Nat.le_max_right ..) (ih _ (List.mem_cons_self ..)).2⟩
    · exact ⟨(ih _ (List.mem_cons_of_mem _ later)).1, (ih _ (List.mem_cons_of_mem _ later)).2⟩

private theorem dense {values : Array Nat} (distinct : values.toList.Nodup) (lo hi : Nat)
    (minEq : lo = values.foldl min values[0]!) (maxEq : hi = values.foldl max lo + 1)
    (count : hi - lo = values.size) : ∀ v, lo ≤ v ∧ v < hi ↔ v ∈ values.toList := by
  have sub : values.toList ⊆ List.range' lo (hi-lo) := by
    intro j mem
    have lower := (fold_bounds values[0]! (List.mem_cons_of_mem _ mem)).1
    have upper := (fold_bounds lo (List.mem_cons_of_mem _ mem)).2
    rw [Array.foldl_toList, ← minEq] at lower
    rw [Array.foldl_toList] at upper
    rw [List.mem_range'_1]
    omega
  have same := perm_of_subset distinct sub (by simp [count])
  intro v
  rw [same.mem_iff,List.mem_range'_1]
  omega

/-- The two source forms emitted by whole-family membership expansion. -/
inductive Test where
  | interval (first last : Nat)
  | choices (items : List Nat)

def Test.accepts : Test → Nat → Prop
  | .interval lo hi, n => lo ≤ n ∧ n ≤ hi
  | .choices items, n => n ∈ items

def Test.fits : Test → Prop
  | .interval lo hi => lo ≤ hi ∧ hi < 2^64
  | .choices xs => xs ≠ [] ∧ xs.Nodup ∧ ∀ i ∈ xs, i < 2^64

def Test.tokens (site : Site) : Test → Array Token
  | .interval lo hi => #[site.token (toString lo),site.token "..=",site.token (toString hi)]
  | .choices xs => (("[" :: List.intersperse "," (xs.map toString) ++ ["]"]).map site.token).toArray

/-- Both emitted forms test exactly the declared values. The interval
    includes both endpoints, even the largest word. -/
theorem Group.membership (h : Group g raw) (site : Site) :
    ∃ form : Test, form.fits ∧ g.membership site = form.tokens site ∧
      ∀ i, form.accepts i ↔ ∃ key, Has raw key i := by
  let values := g.members.map Prod.snd
  let lo := values.foldl min values[0]!
  let hi := values.foldl max lo
  have filled : values.toList ≠ [] := by simpa [values] using h.numbered.1
  have distinct : values.toList.Nodup := by simpa [values] using h.index.legal.values
  have meaning (v : Nat) : v ∈ values.toList ↔ ∃ key, Has raw key v := by
    simp only [values,Array.toList_map,List.mem_map]
    constructor
    · rintro ⟨⟨k,_⟩,ok,rfl⟩
      exact ⟨k,_,h.numbered,ok⟩
    · rintro ⟨k,_,numbered,mem⟩
      exact ⟨(k,v),h.numbered.unique numbered ▸ mem,rfl⟩
  have fits (v : Nat) (mem : v ∈ values.toList) : v < 2^64 := by
    simp only [values,Array.toList_map,List.mem_map] at mem
    obtain ⟨x,present,rfl⟩ := mem
    exact (h.index.legal.bounds x present).2
  unfold CodeGroup.membership
  rw [g.test.get.property, List.map_toArray]
  by_cases compact : hi+1-lo = values.size
  · have nonzero : values.size ≠ 0 := by simpa using filled
    have ordered : lo ≤ hi := by omega
    have interval (i : Nat) : lo ≤ i ∧ i ≤ hi ↔ i ∈ values.toList := by
      rw [← dense distinct lo (hi+1) rfl rfl compact i]
      omega
    refine ⟨.interval lo hi,⟨ordered,fits hi ((interval hi).mp ⟨ordered,Nat.le_refl hi⟩)⟩,?_,
      fun i => (interval i).trans (meaning i)⟩
    simp only [CodeGroup.testWords,Test.tokens,beq_iff_eq]
    rw [if_pos compact]
    rfl
  · refine ⟨.choices values.toList,⟨filled,distinct,fits⟩,?_,meaning⟩
    simp only [CodeGroup.testWords,Test.tokens,beq_iff_eq]
    rw [if_neg compact]

end ViveProofs.Codes
