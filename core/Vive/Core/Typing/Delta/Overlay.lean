-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Typing.Delta.Groups

/-! Some transfers first initialize every field, then replace the
    fields carrying a loan. Their result is a single group write. -/
namespace Vive.Core.Typing

theorem fill_cons (s : Frame) : fillGroup s (i :: ids) v = fillGroup (s.setIfInBounds i (v i)) ids v := rfl

@[simp] theorem fill_size : (fillGroup s ids v).size = s.size := by
  induction ids generalizing s with
  | nil => rfl
  | cons i ids ih => rw [fill_cons,ih,Array.size_setIfInBounds]

theorem fill_at (inside : i < s.size) :
    (fillGroup s ids v)[i]? = if i ∈ ids then some (v i) else s[i]? := by
  induction ids generalizing s with
  | nil => simp [fillGroup]
  | cons j tail ih =>
    rw [fill_cons,ih (by simpa using inside)]
    by_cases same : i = j
    · subst j
      simp [Array.getElem?_setIfInBounds_self_of_lt inside]
    simp [same,Array.getElem?_setIfInBounds_ne (Ne.symm same)]

theorem fill_overlay (sub : extra ⊆ ids) (ok : ∀ i ∈ ids, i ∉ extra → v i = .live) :
    fillGroup (fillGroup s ids (fun _ => .live)) extra v = fillGroup s ids v := by
  apply Array.ext (by simp)
  intro i h₁ h₂
  have inside : i < s.size := by simpa using h₂
  apply Option.some.inj
  rw [←Array.getElem?_eq_getElem h₁,←Array.getElem?_eq_getElem h₂,fill_at (by simpa using inside),fill_at inside,fill_at inside]
  by_cases e : i ∈ extra
  · simp [e,sub e]
  by_cases hit : i ∈ ids
  · simp [e,hit,ok i hit e]
  simp [e,hit]

theorem fill_same (h : ∀ i ∈ ids, a i = b i) : fillGroup s ids a = fillGroup s ids b := by
  induction ids generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [fill_cons,fill_cons,h _ (by simp),ih (fun i m => h i (List.mem_cons_of_mem _ m))]

theorem fill_append : fillGroup s (xs ++ ys) v = fillGroup (fillGroup s xs v) ys v := List.foldl_append

theorem fill_pairs (bindings : List (Nat × Nat)) (h : ∀ p ∈ bindings, v p.1 = SlotState.borrowed p.2) :
    bindings.foldl (fun s p => s.set! p.1 (.borrowed p.2)) s = fillGroup s (bindings.map Prod.fst) v := by
  induction bindings generalizing s with
  | nil => rfl
  | cons hd tl ih =>
    rw [List.foldl_cons,List.map_cons,fill_cons,h _ (by simp),ih (fun p m => h p (List.mem_cons_of_mem _ m))]
    rfl

end Vive.Core.Typing
