-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Ordinals

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Core.Result (bind_ok)

open Vive.Surface (Token Site)

theorem perm_of_subset {xs ys : List α} (distinct : xs.Nodup) (sub : xs ⊆ ys)
    (size : xs.length = ys.length) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x tail ih =>
    obtain ⟨left,right,rfl⟩ := List.append_of_mem (sub (List.mem_cons_self ..))
    have incl : tail ⊆ left ++ right := by
      intro a mem
      have other : a ≠ x := fun eq => (List.nodup_cons.mp distinct).1 (eq ▸ mem)
      have present := sub (List.mem_cons_of_mem x mem)
      simpa [other] using present
    have length : tail.length = (left ++ right).length := by
      simp only [List.length_append,List.length_cons] at size ⊢
      omega
    exact ((ih (List.nodup_cons.mp distinct).2 incl length).cons x).trans List.perm_middle.symm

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
  | interval (first limit : Nat)
  | choices (items : List Nat)

def Test.accepts : Test → Nat → Prop
  | .interval lo hi, n => lo ≤ n ∧ n < hi
  | .choices items, n => n ∈ items

def Test.fits : Test → Prop
  | .interval lo hi => lo < hi ∧ hi < 2^64
  | .choices xs => xs ≠ [] ∧ xs.Nodup ∧ ∀ i ∈ xs, i < 2^64

def Test.tokens (site : Site) : Test → Array Token
  | .interval lo hi => #[site.token (toString lo),site.token "..",site.token (toString hi)]
  | .choices xs => (("[" :: List.intersperse "," (xs.map toString) ++ ["]"]).map site.token).toArray

/-- Both emitted forms test exactly the declared values. The half-open interval
    requires a representable upper bound, including at the largest word. -/
theorem Group.membership (h : Group g raw) (site : Site) :
    ∃ form : Test, form.fits ∧ g.membership site = form.tokens site ∧
      ∀ i, form.accepts i ↔ ∃ key, Has raw key i := by
  let values := g.members.map Prod.snd
  let lo := values.foldl min values[0]!
  let hi := values.foldl max lo + 1
  have filled : values.toList ≠ [] := by simpa [values] using h.numbered.1
  have distinct : values.toList.Nodup := by simpa [values] using h.index.legal.values
  have meaning (v : Nat) : v ∈ values.toList ↔ ∃ key, Has raw key v := by
    simp only [values,Array.toList_map,List.mem_map]
    constructor
    · rintro ⟨⟨k,_⟩,ok,rfl⟩
      exact ⟨k,_,h.numbered,ok⟩
    · rintro ⟨k,_,numbered,mem⟩
      exact ⟨(k,v),h.numbered.unique numbered ▸ mem,rfl⟩
  by_cases compact : hi-lo = values.size ∧ hi < 2^64
  · have nonzero : values.size ≠ 0 := by simpa using filled
    refine ⟨.interval lo hi,⟨by omega,compact.2⟩,?_,fun i => ?_⟩
    · simp only [CodeGroup.membership,Test.tokens,Id.run, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      rw [if_pos compact]
      rfl
    · exact (dense distinct lo hi rfl rfl compact.1 i).trans (meaning i)
  · refine ⟨.choices values.toList,⟨filled,distinct,?_⟩,?_,meaning⟩
    · intro v mem
      simp only [values,Array.toList_map,List.mem_map] at mem
      obtain ⟨x,present,rfl⟩ := mem
      exact (h.index.legal.bounds x present).2
    · simp only [CodeGroup.membership,Test.tokens,Id.run, Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
      rw [if_neg compact]
      rfl

end ViveProofs.Codes
