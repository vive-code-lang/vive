-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Syntax.Alternatives

/-! A standalone vertical bar separates adjacent variant or
    interface arms. Packed words retain embedded bars. -/
namespace ViveProofs.CoreSyntax.Physical.Nominal
open Vive.Core.Syntax.Variants (alternatives)

inductive Sections : List String → List (List String) → Prop
  | done : Sections [] [[]]
  | next (h : Sections words parts) : Sections ("|" :: words) ([] :: parts)
  | word (plain : w ≠ "|") (h : Sections words (part :: parts)) :
      Sections (w :: words) ((w :: part) :: parts)

namespace Sections

theorem atLeastOne (h : Sections ws parts) : parts ≠ [] := by cases h <;> simp

theorem standalone (h : Sections ws parts) : ∀ part ∈ parts, "|" ∉ part := by
  induction h with
  | done => simp
  | next _ ih => exact List.forall_mem_cons.mpr ⟨by simp,ih⟩
  | word plain _ ih =>
    obtain ⟨no,rest⟩ := List.forall_mem_cons.mp ih
    exact List.forall_mem_cons.mpr ⟨by simp [plain.symm,no],rest⟩

def print : List (List String) → List String
  | [] => []
  | [part] => part
  | part :: tail => part ++ "|" :: print tail

theorem original (h : Sections ws parts) : print parts = ws := by
  induction h with
  | done => rfl
  | @next _ parts h ih =>
    cases parts with
    | nil => exact (h.atLeastOne rfl).elim
    | cons x xs => simp [print,ih]
  | @word w _ part parts _ _ ih =>
    cases parts <;> simp [print] at ih ⊢ <;> assumption

private theorem bar : alternatives ("|" :: ws) = [] :: alternatives ws := by simp [alternatives]

private theorem extend (no : x ≠ "|") (h : alternatives ws = g :: gs) :
    alternatives (x :: ws) = (x :: g) :: gs := by
  unfold alternatives at *
  simp [h,no]

theorem parse (h : Sections ws parts) : alternatives ws = parts := by
  induction h with
  | done => rfl
  | next _ ih => rw [bar,ih]
  | word no _ ih => exact extend no ih

theorem all (ws : List String) : Sections ws (alternatives ws) := by
  induction ws with
  | nil => exact .done
  | cons x xs ih =>
    by_cases hit : x = "|"
    · subst x; rw [bar]; exact .next ih
    cases e : alternatives xs with
    | nil => exact (ih.atLeastOne e).elim
    | cons g gs =>
      rw [extend hit e]
      exact .word hit (e ▸ ih)

end Sections

theorem sections_iff : alternatives ws = parts ↔ Sections ws parts :=
  ⟨fun e => e ▸ Sections.all ws,Sections.parse⟩

end ViveProofs.CoreSyntax.Physical.Nominal
