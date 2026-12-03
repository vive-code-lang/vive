-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Flow.Masks
import Vive.Core.IR.Occupancy
import Vive.Core.IR.Traversal
import Vive.Core.Typing.Frame

/-! A freshly captured frame and its incremental mask updates
    implement the same pointwise occupancy rule for both widths. -/

namespace Vive.Core.Check.Flow

theorem occupied (s : SlotState) : bit false s = Typing.occupied s := by cases s <;> rfl

theorem resource (s : SlotState) : bit true s = (Typing.occupied s || (s matches .partitioned _ true)) := by
  cases s <;> rfl

private theorem padding {s : Live} (past : ¬ i < s.size) : bit partitions s[i]! = false := by
  rw [getElem!_def,getElem?_neg s i past]
  cases partitions <;> rfl

private def selected (s : Live) (partitions : Bool) (i : Nat) (mask : Occupancy) : Id (ForInStep Occupancy) :=
  .yield (if bit partitions s[i]! then mask.set i true else mask)

private def blank (width : Nat) := if width ≤ 64 then Occupancy.narrow 0 else .wide {}

private theorem initial_scan (s : Live) :
    occupancyOf s partitions = (forIn (List.range s.size) (blank s.size) (selected s partitions)).run := by
  simp only [occupancyOf,blank,bind_pure,Std.Range.forIn'_eq_forIn'_range']
  congr 1
  unfold forIn
  apply List.forIn'_congr (by simp [List.range_eq_range']) rfl
  intro i hi b
  simp only [selected,getElem!_pos s i (List.mem_range.mp hi)]
  split <;> rfl

private theorem scan (s : Live) (xs : List Nat) (before : Occupancy) (partitions : Bool) (i : Nat) :
    (forIn xs before (selected s partitions)).run.contains i =
      (before.contains i || (xs.contains i && bit partitions s[i]!)) := by
  induction xs generalizing before with
  | nil => simp [Id.run]
  | cons x xs ih =>
    rw [List.forIn_cons]
    change (forIn xs (if bit partitions s[x]! then before.set x true else before) (selected s partitions)).run.contains i = _
    rw [ih]
    by_cases at_ : x = i
    · subst x
      cases bit partitions s[i]! <;> simp
    split <;> simp [List.contains_cons,at_,Ne.symm at_]

def Agrees (partitions : Bool) (mask : Occupancy) (s : Live) := ∀ i, mask.contains i = bit partitions s[i]!

theorem occupancyOf_agrees (s : Live) (partitions : Bool) : Agrees partitions (occupancyOf s partitions) s := by
  intro i
  rw [initial_scan,scan]
  have empty : (blank s.size).contains i = false := by unfold blank; split <;> simp
  rw [empty,Bool.false_or]
  by_cases h : i < s.size
  · have inRange : (List.range s.size).contains i := List.contains_iff_mem.mpr (List.mem_range.mpr h)
    rw [inRange,Bool.true_and]
  simp [padding h]

def changed : IR.Role → Bool
  | .read | .address => false
  | _ => true

def touches (op : Op) (i : Nat) :=
  refreshAll op ||
    op.foldOperands false (fun seen role k => seen || (changed role && k == i)) (fun seen _ => seen)

/-- The incremental updater refreshes exactly the positions visited
    as potential writes, updates or call actuals. A bulk cleanup
    refreshes every position. -/
theorem afterOccupancy_bit (before : Occupancy) (state : Live) (op : Op) (partitions : Bool) (i : Nat) :
    (afterOccupancy before state op partitions).contains i =
      if touches op i then bit partitions state[i]! else before.contains i := by
  unfold afterOccupancy touches
  by_cases bulk : refreshAll op
  · rw [if_pos bulk]
    simp only [bulk,Bool.true_or,if_true]
    exact occupancyOf_agrees _ _ i
  rw [if_neg bulk]
  simp only [Bool.eq_false_iff.mpr bulk,Bool.false_eq_true,if_false,Bool.false_or]
  apply Operation.foldOperands_rel op
    (fun (mask : Occupancy) (picked : Bool) => mask.contains i = if picked then bit partitions state[i]! else before.contains i)
  · rfl
  · intro role k m b h
    cases role <;> by_cases eq : k = i <;> simp [eq,changed,h]
  · exact fun _ _ _ h => h

def Outside (op : Op) (s t : Live) := ∀ i, ¬touches op i → s[i]! = t[i]!

theorem afterOccupancy_agrees (init : Agrees partitions before s) (eff : Outside op s t) :
    Agrees partitions (afterOccupancy before t op partitions) t := by
  intro i
  rw [afterOccupancy_bit]
  split
  · rfl
  rename_i untouched
  rw [init i,eff i untouched]

end Vive.Core.Check.Flow
