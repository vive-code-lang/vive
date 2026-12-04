-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Layout.Bounds

/-! Check the pairwise delimiter conditions in linear time. After
    the first matching delimiter all remaining tokens must be
    strictly beyond its line and distinct from the delimiter. -/
namespace ViveProofs.Grammar.Layout
open Vive.Surface (Token)

private def across (text : String) (next : Nat → Nat → Bool) (x y : Token) :=
  x.text = text → next x.line y.line ∧ y.text ≠ text

private def check (text : String) (next : Nat → Nat → Bool) : List Token → Bool
  | [] => true
  | x::xs => if x.text = text then xs.all (fun y => next x.line y.line && y.text != text) else check text next xs

private theorem outside (ok : ∀ t ∈ ts, t.text ≠ text) : List.Pairwise (across text next) ts := by
  induction ts with
  | nil => exact .nil
  | cons t ts ih =>
    obtain ⟨h,rest⟩ := List.forall_mem_cons.mp ok
    exact .cons (fun _ _ hx => (h hx).elim) (ih rest)

private theorem check_iff : check text next xs ↔ xs.Pairwise (across text next) := by
  induction xs with
  | nil => simp [check]
  | cons a xs ih =>
    rw [check,List.pairwise_cons]
    by_cases h : a.text = text
    · simp [across,h,List.all_eq_true]
      exact fun all => outside (fun _ mem => (all _ mem).2)
    · simp [across,h,ih]

def spaced : List Token → Bool
  | [] => false
  | x::xs => x.column == 1 && tableStart x xs &&
    check "[" (fun a b => a < b) (x::xs) && check "]" (fun a b => a > b) (x::xs).reverse

theorem spaced_iff : spaced xs ↔ Spaced xs := by
  cases xs with
  | nil => simp [spaced,Spaced]
  | cons a xs =>
    rw [spaced,Spaced]
    simp only [Bool.and_eq_true,beq_iff_eq,check_iff,List.pairwise_reverse,across,decide_eq_true_eq,
      and_assoc,←List.pairwise_and_iff]
    rfl

end ViveProofs.Grammar.Layout
