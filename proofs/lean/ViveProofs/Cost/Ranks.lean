-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.JoinProof
import ViveProofs.Cost.Worklist

/-! Per-slot precision in source admission. A non-loan can lose a
    field projection once, and its occupancy once if forgettable.
    Only read loans can extend the set of possible parent indices. -/
namespace ViveProofs.Cost.Admission

open Vive.Core Check
open Worklist (weight)

def height (slots : Nat) := slots * (slots + 3) + 1

def slotBudget (n : Nat) (s : Slot) :=
  if s.ty.isLoan then n+3 else if s.canForget then 2 else 1

def capacity (slots : List Slot) := weight (slotBudget slots.length) slots + 1

theorem capacity_le (slots : List Slot) : capacity slots ≤ height slots.length := by
  have bound (s : Slot) (_ : s ∈ slots) : slotBudget slots.length s ≤ slots.length+3 := by
    unfold slotBudget; split <;> (try split) <;> omega
  exact Nat.add_le_add_right (Worklist.weight_le _ slots bound) 1

private theorem amount (slots : List Slot) (n : Nat) :
    weight (slotBudget n) slots = slots.length + (n+2) * slots.countP (·.ty.isLoan) +
      slots.countP (fun s => !s.ty.isLoan && s.canForget) := by
  induction slots with
  | nil => simp
  | cons x xs ih =>
    by_cases loan : x.ty.isLoan <;> by_cases forget : x.canForget <;>
      simp [List.countP_cons,slotBudget,loan,forget,ih,Nat.mul_add] <;> omega

/-- Add one initial activation, one potential projection per slot,
    the parent-set width of each loan, and a unit for each forgettable
    non-loan. This is at most 1+2S in a frame with no loan slots. -/
theorem capacity_eq (slots : List Slot) :
    capacity slots = slots.length + (slots.length+2) * slots.countP (·.ty.isLoan) +
      slots.countP (fun s => !s.ty.isLoan && s.canForget) + 1 := by
  rw [capacity,amount]

theorem no_loans (ok : ∀ s ∈ slots, s.ty.isLoan = false) : capacity slots ≤ slots.length * 2 + 1 := by
  have bound (s : Slot) (hit : s ∈ slots) : slotBudget slots.length s ≤ 2 := by
    simp only [slotBudget,ok s hit,Bool.false_eq_true,if_false]
    split <;> omega
  exact Nat.add_le_add_right (Worklist.weight_le _ slots bound) 1

private def simple (s : Slot) (v : SlotState) :=
  (if v matches .borrowed _ (some _) then 1 else 0) +
    (if s.canForget && v != .maybeScalar then 1 else 0)

private def score (n : Nat) (s : Slot) (v : SlotState) :=
  if s.ty.isLoan then slotRank n v else simple s v

private theorem slot_bound (n : Nat) (s : Slot) (v : SlotState) : score n s v ≤ slotBudget n s := by
  by_cases loan : s.ty.isLoan
  · simpa [score,slotBudget,loan] using slotRank_bound n v
  have bit (b : Bool) : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
  have field := bit (v matches .borrowed _ (some _))
  by_cases forget : s.canForget
  · have ordinary := bit (s.canForget && v != .maybeScalar)
    simpa only [score,slotBudget,if_neg loan,if_pos forget,simple] using Nat.add_le_add field ordinary
  · simpa [score,slotBudget,simple,loan,forget] using field

private theorem projected (s : Slot) (diff : SlotState.borrowed i field ≠ .borrowed i) :
    simple s (.borrowed i) < simple s (.borrowed i field) := by
  cases field <;> first | contradiction | simp [simple]

private theorem erased (s : Slot) (free : s.canForget) (diff : value ≠ SlotState.maybeScalar) :
    simple s .maybeScalar < simple s value := by
  simp [simple,free,diff]

private theorem one (hit : joinDifferent slots i a b = .ok x) (diff : a ≠ x) :
    score slots.size slots[i]! x < score slots.size slots[i]! a := by
  by_cases loan : slots[i]!.ty.isLoan
  · simpa [score,loan] using (joinDifferent_rank hit).resolve_left diff
  simp only [score,if_neg loan]
  simp only [joinDifferent,if_neg loan,pure_bind] at hit
  repeat' split at hit <;> try contradiction
  all_goals cases Except.ok.inj hit; first | exact projected _ diff | exact erased _ (by assumption) diff

def frame (slots : Array Slot) (values : Live) :=
  weight (fun i => score slots.size slots[i]! values[i]!) (List.range slots.size)

private theorem ordered (slots : Array Slot) : (List.range slots.size).map (slots[·]!) = slots.toList := by
  apply List.ext_getElem
  · simp
  intro i h _
  simp only [List.length_map,List.length_range] at h
  simp [getElem!_pos slots i h]

private theorem monotone (xs : List α) {f g : α → Nat} (all : ∀ i ∈ xs, f i ≤ g i) :
    weight f xs ≤ weight g xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    exact Nat.add_le_add first (ih rest)

theorem frame_lt (slots : Array Slot) (values : Live) : frame slots values < capacity slots.toList := by
  simp only [frame,capacity,Array.length_toList]
  conv => rhs; rw [←ordered slots]
  simp only [weight,List.map_map,Function.comp_def]
  apply Nat.lt_succ_of_le
  exact monotone _ (fun _ _ => slot_bound slots.size _ _)

private theorem strict (xs : List α) {f g : α → Nat} (all : ∀ i ∈ xs, f i ≤ g i)
    (mem : a ∈ xs) (drop : f a < g a) : weight f xs < weight g xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp all
    rcases List.mem_cons.mp mem with rfl | h
    · exact Nat.add_lt_add_of_lt_of_le drop (monotone _ rest)
    · exact Nat.add_lt_add_of_le_of_lt first (ih rest h)

/-- Every accepting revision lowers the role-sensitive frame rank. -/
theorem join (width : old.size = slots.size) (run : joinLive slots old next = .ok (some revised)) :
    revised.size = slots.size ∧ frame slots revised < frame slots old := by
  obtain ⟨len,changed,each⟩ := joinLive_changes width run
  have witness : ∃ i < slots.size, old[i]! ≠ revised[i]! := by
    apply Classical.byContradiction
    intro none
    apply changed
    apply Array.ext (width.trans len.symm)
    intro i hi hj
    have same : old[i]! = revised[i]! := Classical.byContradiction (fun diff => none ⟨i,width ▸ hi,diff⟩)
    simpa [getElem!_pos old i hi,getElem!_pos revised i hj] using same
  obtain ⟨i,lt,diff⟩ := witness
  refine ⟨len,strict _ ?_ (List.mem_range.mpr lt) (one (each i lt diff) diff)⟩
  intro j hj
  by_cases same : old[j]! = revised[j]!
  · simp [same]
  · exact Nat.le_of_lt (one (each j (List.mem_range.mp hj) same) same)

end ViveProofs.Cost.Admission
