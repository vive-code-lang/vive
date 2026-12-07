-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.Naming.Index

/-! Each published predecessor is the entry edge or the selected exit of a visited instruction. -/
namespace ViveProofs.Optimization.Naming
open Vive.Core SSA SSA.Builder
def outputs (code : Array Vive.Core.Instr) (live : Array Bool) (pc : Nat) :=
  if live[pc]?.getD false then SSA.successors code[pc]! else []

def insertEdge (prev : Nat) (preds : Preds) (item : Nat × Exit) :=
  preds.modify item.1 (.from prev item.2 :: ·)

def links (code : Array Vive.Core.Instr) (live : Array Bool) (preds : Preds) (pc : Nat) :=
  (outputs code live pc).foldl (insertEdge pc) preds

private abbrev Batch := MProd (Array SiteEffects) Preds

private theorem projection (xs : List Nat) (init : Batch)
    (step : (i : Nat) → i ∈ xs → Batch → Id (ForInStep Batch)) (update : Preds → Nat → Preds)
    (one : ∀ i h s, ∃ t, step i h s = .yield t ∧ t.snd = update s.snd i) :
    (forIn' xs init step).snd = xs.foldl update init.snd := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨v,move,got⟩ := one x (by simp) init
    rw [List.forIn'_cons,move,Id.bind_eq]
    simp only
    rw [ih v _ (fun i h => one i (.tail _ h)),got,List.foldl_cons]

theorem preds_eq (code : Array Vive.Core.Instr) :
    (collect deferred code live ret clean calls kept).2 =
      ((List.range code.size).foldl (links code live) (Array.replicate code.size [])).modify 0 (.entry :: ·) := by
  unfold collect
  simp only [Id.run,Id.bind_eq,Id.pure_eq]
  rw [Std.Range.forIn'_eq_forIn'_range',projection (update:=links code live)]
  · simp [Std.Range.size,List.range_eq_range']
  intro i hi s
  have bound : i < code.size := by simpa [Std.Range.size] using hi
  simp only [links,outputs,getElem!_pos code i bound]
  cases live[i]?.getD false <;> refine ⟨_,rfl,?_⟩
  · rfl
  exact List.forIn_pure_yield_eq_foldl (fun x s => insertEdge i s x) _

private theorem width (xs : List (Nat × Exit)) (start : Preds) :
    (xs.foldl (insertEdge prev) start).size = start.size := by
  induction xs generalizing start with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,ih]; simp [insertEdge]

private theorem prepended (s : Preds) (hi : j < s.size) (x : Edge) :
    e ∈ (s.modify k (x :: ·))[j]! ↔ e ∈ s[j]! ∨ (k = j ∧ e = x) := by
  by_cases eq : k = j <;> simp [getElem!_def,hi,Array.getElem_modify,eq,or_comm]

private theorem items (xs : List (Nat × Exit)) (s : Preds) (hi : j < s.size) :
    e ∈ (xs.foldl (insertEdge prev) s)[j]! ↔ e ∈ s[j]! ∨ ∃ side, (j,side) ∈ xs ∧ e = .from prev side := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨k,side⟩ := x
    rw [List.foldl_cons,ih _ (by simpa [insertEdge] using hi),insertEdge,prepended s hi]
    by_cases h : k = j
    · simp [h,or_and_right,exists_or,or_assoc,eq_comm]
    simp [h,Ne.symm h,or_and_right,exists_or,or_assoc]

private theorem count (xs : List Nat) (start : Preds) :
    (xs.foldl (links code live) start).size = start.size := by
  induction xs generalizing start with
  | nil => rfl
  | cons _ _ ih => rw [List.foldl_cons,ih,links,width]

private theorem all (xs : List Nat) (s : Preds) (hi : j < s.size) :
    e ∈ (xs.foldl (links code live) s)[j]! ↔
      e ∈ s[j]! ∨ ∃ pc ∈ xs, ∃ side, (j,side) ∈ outputs code live pc ∧ e = .from pc side := by
  induction xs generalizing s with
  | nil => simp
  | cons pc xs ih =>
    rw [List.foldl_cons,ih _ (by simpa [links,width] using hi),links,items _ s hi]
    simp [or_assoc]

theorem predecessors (code : Array Vive.Core.Instr) (inside : j < code.size) :
    e ∈ (collect deferred code live ret clean calls kept).2[j]! ↔ (j = 0 ∧ e = .entry) ∨
      ∃ pc, pc < code.size ∧ ∃ side, (j,side) ∈ outputs code live pc ∧ e = .from pc side := by
  rw [preds_eq,prepended _ (by simpa [count] using inside),all _ _ (by simpa using inside)]
  simp [getElem!_def,inside,eq_comm,or_comm]

end ViveProofs.Optimization.Naming
