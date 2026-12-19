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

theorem preds_eq (code : Array Vive.Core.Instr) :
    (collect deferred code live ret clean calls kept).2 =
      (((List.range code.size).foldl (links code live) (Array.replicate code.size [])).modify 0 (.entry :: ·)).map List.reverse := by
  unfold collect
  dsimp only
  apply congrArg (fun edges : Preds => (edges.modify 0 (.entry :: ·)).map List.reverse)
  apply foldInvariant (P:=fun n (s : Array SiteEffects × Preds) =>
    s.2 = (List.range n).foldl (links code live) (Array.replicate code.size []))
  · rfl
  intro pc bound q ih
  obtain ⟨es,edges⟩ := q
  dsimp only at ih
  simp only [List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil,links,outputs,getElem!_pos code pc bound]
  cases live[pc]?.getD false <;> simp [ih]
  rfl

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

private theorem member_order (preds : Preds) (i : Nat) :
    e ∈ (preds.map List.reverse)[i]! ↔ e ∈ preds[i]! := by
  simp only [getElem!_def,Array.getElem?_map]
  cases preds[i]? <;> simp

theorem predecessors (code : Array Vive.Core.Instr) (inside : j < code.size) :
    e ∈ (collect deferred code live ret clean calls kept).2[j]! ↔ (j = 0 ∧ e = .entry) ∨
      ∃ pc, pc < code.size ∧ ∃ side, (j,side) ∈ outputs code live pc ∧ e = .from pc side := by
  rw [preds_eq,member_order,prepended _ (by simpa [count] using inside),all _ _ (by simpa using inside)]
  simp [getElem!_def,inside,eq_comm,or_comm]

end ViveProofs.Optimization.Naming
