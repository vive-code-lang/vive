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

private theorem unpack (xs : List SlotState) (p : Bool) (i : Nat) (small : i < 64) :
    (xs.foldr (shiftIn p) 0).toNat.testBit i = bit p xs[i]! := by
  induction xs generalizing i with
  | nil => cases p <;> simp [getElem!_def] <;> rfl
  | cons h xs ih =>
    rw [List.foldr_cons,shiftIn,UInt64.toNat_or,UInt64.toNat_shiftLeft,
      Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
    have one (k) : Nat.testBit 1 k = decide (0 = k) := @Nat.testBit_two_pow 0 k
    cases i with
    | zero => cases e : bit p h <;> simp [e]
    | succ i =>
      cases bit p h <;> simp [one,small,ih i (by omega),getElem!_def]

private theorem word_bit (s : Live) (p : Bool) (start i : Nat) (small : i < 64) :
    (occupancyWord s p start).toNat.testBit i = bit p s[start + i]! := by
  change (s.foldr (shiftIn p) 0 (start+64) start).toNat.testBit i = _
  unfold Array.foldr
  rw [Array.foldrM_start_stop]
  change ((s.extract start (start+64)).foldr (shiftIn p) 0).toNat.testBit i = _
  rw [←Array.foldr_toList,unpack _ _ _ small]
  simp only [getElem!_def,Array.getElem?_toList,Array.getElem?_extract]
  by_cases found : start + i < s.size
  · rw [if_pos (by omega)]
  rw [if_neg (by omega),getElem?_neg s _ found]

private abbrev Words := Std.TreeMap Nat UInt64

private def put (word : Nat → UInt64) (i : Nat) (ws : Words) : Id (ForInStep Words) :=
  .yield (if word i == 0 then ws else ws.insert i (word i))

private theorem lookup (word : Nat → UInt64) (xs : List Nat) (ws : Words) (i : Nat) :
    (forIn xs ws (put word)).run.getD i 0 = if i ∈ xs ∧ word i ≠ 0 then word i else ws.getD i 0 := by
  induction xs generalizing ws with
  | nil => simp [Id.run]
  | cons x xs ih =>
    rw [List.forIn_cons]
    change (forIn xs (if word x == 0 then ws else ws.insert x (word x)) (put word)).run.getD i 0 = _
    rw [ih]
    by_cases same : x = i
    · subst x
      by_cases empty : word i = 0 <;> simp [empty]
    by_cases empty : word x = 0 <;> simp [same,Ne.symm same,empty,Std.TreeMap.getD_insert]

def Agrees (partitions : Bool) (mask : Occupancy) (s : Live) := ∀ i, mask.contains i = bit partitions s[i]!

theorem occupancyOf_agrees (s : Live) (partitions : Bool) : Agrees partitions (occupancyOf s partitions) s := by
  intro i
  unfold occupancyOf
  split
  · change (occupancyWord s partitions 0).toNat.testBit i = _
    by_cases first : i < 64
    · simpa using word_bit s partitions 0 i first
    rw [padding (by omega)]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (UInt64.toNat_lt _) (Nat.pow_le_pow_right (by decide) (by omega)))
  let word k := occupancyWord s partitions (64*k)
  change (Occupancy.wide (forIn [:(s.size+63)/64] {} (put word)).run).contains i = _
  rw [Occupancy.contains_wide,Std.Range.forIn_eq_forIn_range',lookup]
  have eq : (word (i/64)).toNat.testBit (i%64) = bit partitions s[i]! := by
    dsimp only [word]
    rw [word_bit _ _ _ _ (by omega),show 64*(i/64)+i%64 = i by omega]
  simp only [Std.Range.size,Nat.sub_zero,Nat.add_sub_cancel,Nat.div_one,←List.range_eq_range',List.mem_range]
  by_cases inside : i / 64 < (s.size + 63) / 64
  · by_cases empty : word (i/64) = 0 <;> simp [inside,empty,← eq]
  simp [inside,padding (s := s) (i := i) (by omega)]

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
