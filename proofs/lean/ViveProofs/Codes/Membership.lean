-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Codes.Ordinals
import ViveProofs.Lists

namespace ViveProofs.Codes
open Vive.Surface.Frame
open Vive.Surface (Token Site)

theorem perm_of_subset {xs ys : List α} (distinct : xs.Nodup) (sub : xs ⊆ ys)
    (size : xs.length = ys.length) : xs.Perm ys :=
  Lists.perm_of_bounded_subset distinct sub (Nat.le_of_eq size.symm)

private theorem covers (xs : List Entry) (lo hi : Nat)
    (mem : (lo ≤ j ∧ j ≤ hi) ∨ j ∈ xs.map Prod.snd) :
    xs.foldl (fun n m => min n m.2) lo ≤ j ∧ j ≤ xs.foldl (fun n m => max n m.2) hi := by
  induction xs generalizing lo hi with
  | nil => simpa using mem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [List.map_cons,List.mem_cons] at mem
    rcases mem with prev | rfl | later
    · exact .inl ⟨Nat.le_trans (Nat.min_le_left ..) prev.1,Nat.le_trans prev.2 (Nat.le_max_left ..)⟩
    · exact .inl ⟨Nat.min_le_right ..,Nat.le_max_right ..⟩
    · exact .inr later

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
  let first := g.members[0]!.2
  let lo := g.members.foldl (fun n m => min n m.2) first
  let hi := g.members.foldl (fun n m => max n m.2) lo
  let values := g.members.toList.map Prod.snd
  have filled : values ≠ [] := by simpa [values] using h.numbered.1
  have distinct : values.Nodup := h.index.legal.values
  have meaning (v : Nat) : v ∈ values ↔ ∃ key, Has raw key v := by
    simp only [values,List.mem_map]
    constructor
    · rintro ⟨⟨k,_⟩,ok,rfl⟩
      exact ⟨k,_,h.numbered,ok⟩
    · rintro ⟨k,_,numbered,mem⟩
      exact ⟨(k,v),h.numbered.unique numbered ▸ mem,rfl⟩
  have fits (v : Nat) (mem : v ∈ values) : v < 2^64 := by
    obtain ⟨x,present,rfl⟩ := List.mem_map.mp mem
    exact (h.index.legal.bounds x present).2
  unfold CodeGroup.membership
  rw [g.test.get.property,List.map_toArray]
  by_cases compact : hi+1-lo = g.members.size
  · have nonzero : g.members.size ≠ 0 := by simpa [values] using filled
    have ordered : lo ≤ hi := by omega
    have sub : values ⊆ List.range' lo g.members.size := by
      intro j mem
      have hit := covers g.members.toList first lo (.inr mem)
      simp only [Array.foldl_toList] at hit
      change lo ≤ j ∧ j ≤ hi at hit
      rw [List.mem_range'_1]
      omega
    have same := perm_of_subset distinct sub (by simp [values])
    have interval (i : Nat) : lo ≤ i ∧ i ≤ hi ↔ i ∈ values := by
      rw [same.mem_iff,List.mem_range'_1]
      omega
    refine ⟨.interval lo hi,⟨ordered,fits hi ((interval _).mp ⟨ordered,Nat.le_refl _⟩)⟩,?_,
      fun i => (interval i).trans (meaning i)⟩
    simp only [CodeGroup.testWords,Test.tokens,beq_iff_eq]
    rw [if_pos compact]
    rfl
  · refine ⟨.choices values,⟨filled,distinct,fits⟩,?_,meaning⟩
    simp only [CodeGroup.testWords,Test.tokens,beq_iff_eq]
    rw [if_neg compact]
    simp [values,Function.comp_def]

end ViveProofs.Codes
