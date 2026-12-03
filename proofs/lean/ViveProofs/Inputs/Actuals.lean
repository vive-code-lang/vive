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

private theorem disabled (xs : WordSlots) :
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

private theorem enabled {xs : WordSlots} (on : Ready p xs i) : xs[i]!.isSome := by
  obtain ⟨_,hit,_⟩ := on
  obtain ⟨bound,at_⟩ := Array.getElem?_eq_some_iff.mp hit
  rw [getElem!_pos xs i bound,at_]
  rfl

private theorem checked (xs : WordSlots) (op : Op) :
    Ready p (restrict op xs j) i ↔ Ready p xs i ∧ (i = j → SlotUse.disjoint i op) := by
  unfold restrict
  split
  · rename_i w
    rw [Array.set!_eq_setIfInBounds,disabled]
    by_cases eq : i = j
    · have off := (Bool.and_eq_true_iff.mp w).2
      simp only [Bool.not_eq_eq_eq_not,Bool.not_true] at off
      simp [eq,off]
    · simp [eq]
  · rename_i safe
    refine ⟨fun x => ⟨x,?_⟩,And.left⟩
    intro eq
    subst j
    simpa [enabled x] using safe

private theorem visited (ns : List Nat) (xs : WordSlots) (op : Op) :
    Ready p (ns.foldl (restrict op) xs) i ↔ Ready p xs i ∧ (i ∈ ns → SlotUse.disjoint i op) := by
  induction ns generalizing xs with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons,ih,checked,List.mem_cons]
    by_cases eq : i = a <;> by_cases inside : i ∈ t <;> simp_all

theorem kept (xs : WordSlots) (op : Op) : Ready p (restrictAll op xs) i ↔ Ready p xs i ∧ SlotUse.disjoint i op := by
  have bound : Ready p xs i → i < xs.size := fun ⟨_,hit,_⟩ => (Array.getElem?_eq_some_iff.mp hit).1
  simp only [restrictAll,Id.run,Std.Range.forIn_eq_forIn_range',List.forIn_pure_yield_eq_foldl,pure_bind,bind_pure]
  change Ready p ((List.range' 0 _).foldl (restrict op) xs) i ↔ _
  rw [visited]
  constructor
  · rintro ⟨h,a⟩
    exact ⟨h,a (by simpa [← List.range_eq_range'] using bound h)⟩
  · exact fun h => ⟨h.1,fun _ => h.2⟩

theorem initial (q : CheckedProc) : Ready p (ScalarInputs.initial q) i ↔ Kind.word.initial q i := by
  unfold Ready ScalarInputs.initial Kind.initial Kind.eligible
  simp only [List.getElem?_toArray,List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
  cases q.decl.args[i]?
  · simp
  rename_i slot
  by_cases cond : slot.ty = .word ∧ eligible q i <;> simp [cond,Contains]

end ViveProofs.Inputs.Word
