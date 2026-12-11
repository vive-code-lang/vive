-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inputs.Bodies

/-! Equations for the word eligibility array. An actual used twice
    contributes two obligations. A window or local write clears its row. -/
namespace ViveProofs.Inputs.Word
open Vive.Core ScalarInputs

def Ready (p : Available) (xs : WordSlots) (i : Nat) :=
  ∃ uses, xs[i]? = some (some uses) ∧ Contains p uses

def Send (p : Available) (i : Nat) (name : String) (window : Nat → Bool) (actual : Nat × Nat) :=
  actual.1 = i → p (name,actual.2) ∧ window actual.2 = false

private theorem passed (a : Nat × Nat) :
    Ready p (pass name w xs a) i ↔ Ready p xs i ∧ Send p i name w a := by
  obtain ⟨x,j⟩ := a
  unfold pass
  dsimp only
  cases e : xs[x]?
  · by_cases eq : x = i
    · subst i; simp [Ready,e]
    · simp [Send,eq]
  rename_i v
  cases v
  · by_cases eq : x = i
    · subst i; simp [Ready,e]
    · simp [Send,eq]
  have bound := (Array.getElem?_eq_some_iff.mp e).1
  unfold Ready Send
  simp only [Array.set!_eq_setIfInBounds,Array.getElem?_setIfInBounds,if_pos bound]
  by_cases eq : x = i
  · subst i
    cases w j <;> simp [e,contains_cons,and_comm]
  · simp [eq]

theorem call (args : List (Nat × Nat)) (xs : WordSlots) :
    Ready p (args.foldl (pass name w) xs) i ↔ Ready p xs i ∧ ∀ a ∈ args, Send p i name w a := by
  induction args generalizing xs with
  | nil => simp
  | cons a rest ih => rw [List.foldl_cons,ih,passed,List.forall_mem_cons,and_assoc]

theorem disabled (xs : WordSlots) :
    Ready p (xs.setIfInBounds j none) i ↔ Ready p xs i ∧ i ≠ j := by
  unfold Ready
  simp only [Array.getElem?_setIfInBounds]
  by_cases e : j = i
  · subst j
    by_cases h : i < xs.size <;> simp [h]
  · simp [e,Ne.symm e]

theorem drop (changed : List Nat) (xs : WordSlots) :
    Ready p (changed.foldl (fun rows i => rows.setIfInBounds i none) xs) i ↔ Ready p xs i ∧ i ∉ changed := by
  induction changed generalizing xs with
  | nil => simp
  | cons j rest ih => rw [List.foldl_cons,ih,disabled,List.mem_cons,not_or,and_assoc]

theorem initial (q : CheckedProc) :
    Ready p (ScalarInputs.initial q) i ∧ AddressFree q.code.toList i ↔ Kind.word.initial q i := by
  unfold Ready ScalarInputs.initial Kind.initial Kind.eligible
  simp only [withAllowedSlots_eq,Array.getElem?_mapIdx,List.getElem?_toArray]
  cases q.decl.args[i]?
  · simp
  rename_i slot
  by_cases value : slot.ty = .word <;> cases eligible q i <;> simp [value,Contains]

end ViveProofs.Inputs.Word
