-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashSet.Lemmas
import Vive.Compiler.Correspondence.SignedWord.Representation

/-! Enclose an axis of fixed-width byte rows in an allocation.
    Strides and origins use mathematical integers. -/
namespace ViveProofs.Arithmetic

structure Axis where
  width : Nat
  count : Nat
  stride : Int

namespace Axis

def ofWords (width count stride : UInt64) : Axis :=
  ⟨width.toNat, count.toNat, Vive.Compiler.Correspondence.SignedWord.integer stride⟩

abbrev empty (a : Axis) := a.count = 0 ∨ a.width = 0

def travel (a : Axis) := (a.count-1) * a.stride.natAbs

def first (a : Axis) := if a.empty then 0 else if a.stride < 0 then a.travel else 0
def span (a : Axis) := if a.empty then 0 else a.travel + a.width

/-- Every nonempty row is contained in the allocation, including its last byte. -/
def Covers (a : Axis) (origin : Int) (capacity : Nat) :=
  ∀ i : Nat, i < a.count → a.width ≠ 0 →
    0 ≤ origin + i*a.stride ∧ origin + i*a.stride + a.width ≤ capacity

theorem covers_iff (a : Axis) (o : Int) (n : Nat) :
    a.Covers o n ↔ a.empty ∨ (a.first : Int) ≤ o ∧ o + a.span ≤ (n:Int) + a.first := by
  by_cases e : a.empty
  · simp only [e,true_or,iff_true]
    intro i hi hw
    unfold empty at e
    omega
  have count : 0 < a.count := by unfold empty at e; omega
  have width : a.width ≠ 0 := by unfold empty at e; omega
  have distance (i : Nat) : (i:Int)*a.stride =
      if a.stride < 0 then -(↑(i*a.stride.natAbs):Int) else ↑(i*a.stride.natAbs) := by
    rw [Int.natCast_mul]
    split
    · rw [← Int.mul_neg,show -(↑a.stride.natAbs : Int) = a.stride by omega]
    · rw [show (↑a.stride.natAbs : Int) = a.stride by omega]
  simp only [first,span,e,false_or,↓reduceIte]
  constructor
  · intro h
    have left := h 0 count width
    have right := h (a.count-1) (by omega) width
    rw [distance] at right
    unfold travel
    split <;> simp_all only [↓reduceIte] <;> omega
  · rintro ⟨start,stop⟩ i hi _
    have bound : i*a.stride.natAbs ≤ a.travel := Nat.mul_le_mul_right _ (by omega)
    rw [distance]
    split <;> simp_all only [↓reduceIte] <;> omega

theorem minimal (a : Axis) :
    a.Covers a.first a.span ∧ ∀ o n : Nat, a.Covers o n → a.first ≤ o ∧ a.span ≤ n := by
  constructor
  · rw [covers_iff]; right; omega
  · intro o n fits
    rcases (covers_iff ..).mp fits with e|bounds
    · simp [first,span,e]
    · omega

/-- Enclosing the columns of each row and then enclosing those spans
    gives exactly the allocations that contain all cells. -/
theorem rectangle (rows cells : Axis) (width : rows.width = cells.span)
    (origin : Int) (capacity : Nat) :
    (∀ i : Nat, i < rows.count → cells.Covers (origin + i*rows.stride) capacity) ↔
      rows.Covers (origin - cells.first) capacity := by
  by_cases e : cells.empty
  · have zero : rows.empty := .inr (by simp [width,span,e])
    simp [covers_iff,e,zero]
  have filled : rows.width ≠ 0 := by
    rw [width,span,if_neg e]
    unfold empty at e
    omega
  constructor
  · intro all i hi _
    have bounds := ((covers_iff ..).mp (all i hi)).resolve_left e
    omega
  · intro all i hi
    have := all i hi filled
    rw [covers_iff]; right; omega

def packet (a : Axis) : Option (List UInt64) :=
  if a.span < 2^64 then some [a.first.toUInt64,a.span.toUInt64] else none

theorem fits (a : Axis) : a.packet.isSome ↔ ∃ o n : Nat, a.Covers o n ∧ n < 2^64 := by
  simp only [packet]
  split
  · exact ⟨fun _ => ⟨_,_,a.minimal.1,by assumption⟩,fun _ => rfl⟩
  · constructor
    · intro h; cases h
    · rintro ⟨o,n,h,lt⟩; have := a.minimal.2 o n h; omega

theorem packet_exact {a : Axis} (hit : a.packet = some xs) : xs.map UInt64.toNat = [a.first,a.span] := by
  have small : a.first ≤ a.span := by unfold first span; split <;> (try split) <;> omega
  unfold packet at hit; split at hit <;> try contradiction
  cases hit
  simp; omega

/-- For point addresses, check the inclusive last address. This admits
    the upper endpoint of the word domain without adding one to it. -/
theorem starts_fit (a : Axis) (point : a.width = 1) (origin capacity : Nat) :
    a.Covers origin capacity ↔
      a.count = 0 ∨ a.first ≤ origin ∧ origin - a.first + a.travel < capacity := by
  rw [covers_iff,span]
  simp only [empty,point,Nat.one_ne_zero,or_false]
  split <;> omega

/-- Count starting addresses by slot, given the normalized endpoint slots. -/
def slotCount (count lower upper : Nat) :=
  if count = 0 then 0 else min (count - 1) (upper - lower) + 1

theorem slotCount_le (count lower upper : Nat) : slotCount count lower upper ≤ count := by
  unfold slotCount; split <;> omega

private theorem divide (hw : 0 < w) (h : x ≤ y) : x / w ≤ y / w :=
  (Nat.le_div_iff_mul_le hw).mpr (Nat.le_trans (Nat.div_mul_le_self x w) h)

private theorem progress (base step i : Nat) (hw : 0 < w) :
    if step < w then (base+i*step) / w ≤ base / w + i
    else base / w + i ≤ (base+i*step) / w := by
  rw [←Nat.add_mul_div_right base i hw]
  split <;> apply divide hw <;> exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

/-- The order may be reversed. Repeated addresses, including a zero step,
    contribute just one slot. Arithmetic here is exact. -/
theorem distinct_slots (base step width count : Nat) (hw : 0 < width) (reverse : Bool) :
    let bin := fun i => (base + i*step) / width
    let row := (List.range count).map bin
    (Std.HashSet.ofList (if reverse then row.reverse else row)).size =
      slotCount count (bin 0) (bin (count-1)) := by
  intro f row
  have order (xs : List Nat) :
      (Std.HashSet.ofList (if reverse then xs.reverse else xs)).Equiv (Std.HashSet.ofList xs) := by
    apply Std.HashSet.Equiv.of_forall_mem_iff
    cases reverse <;> simp [Std.HashSet.mem_iff_contains]
  rw [(order row).size_eq]
  let bins := fun n => Std.HashSet.ofList ((List.range n).map f)
  change (bins count).size = _
  clear row order
  have mono {i j} (le : i ≤ j) : f i ≤ f j :=
    divide hw (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _)
  induction count with
  | zero => simp [bins,slotCount]
  | succ n ih =>
    have more : (bins (n+1)).Equiv ((bins n).insert (f n)) := by
      apply Std.HashSet.Equiv.of_forall_mem_iff
      intro b
      simp [bins,Std.HashSet.mem_iff_contains,List.range_succ,or_comm]
      rw [eq_comm (a:=b)]
    rw [more.size_eq,Std.HashSet.size_insert,ih]
    cases n with
    | zero => simp [bins,slotCount]
    | succ k =>
      have next := mono (show k ≤ k+1 by omega)
      have repeated : f (k+1) ∈ bins (k+1) ↔ f (k+1) = f k := by
        simp [bins,Std.HashSet.mem_iff_contains]
        constructor
        · rintro ⟨i,hi,e⟩
          have := mono (show i ≤ k by omega)
          omega
        · exact fun eq => ⟨k,by omega,eq.symm⟩
      have total := progress base step k hw
      have last := progress (base+k*step) step 1 hw
      simp only [Nat.one_mul,Nat.add_assoc,←Nat.succ_mul] at last
      have lower := mono (Nat.zero_le k)
      simp only [repeated,slotCount,Nat.succ_ne_zero,↓reduceIte,Nat.succ_sub_one]
      simp only [Nat.succ_eq_add_one,f,Nat.zero_mul,Nat.add_zero] at lower next last ⊢
      by_cases dense : step < width <;> simp only [dense,↓reduceIte] at total last <;> split <;> omega

/-- After checking the two endpoints, a large step visits a fresh slot
    every time. For a smaller step the quotient difference plus one
    fits a word, even if the last address is 2^64 - 1. -/
theorem affine_slot_count (first last count step width : UInt64) (reverse : Bool)
    (valid : count ≠ 0 → 0 < width.toNat ∧
      last.toNat = first.toNat + (count.toNat - 1) * step.toNat) :
    let slot := fun i => (first.toNat + i * step.toNat) / width.toNat
    let row := (List.range count.toNat).map slot
    (if count = 0 then 0 else if step ≥ width then count
      else last / width - first / width + 1).toNat =
      (Std.HashSet.ofList (if reverse then row.reverse else row)).size := by
  by_cases z : count = 0
  · subst count; simp
  obtain ⟨hw,stop⟩ := valid z
  dsimp only
  rw [distinct_slots _ _ _ _ hw]
  have pos : count.toNat ≠ 0 := fun h => z (UInt64.toNat_inj.mp h)
  have lower := divide hw (show first.toNat ≤ last.toNat by omega)
  have total := progress first.toNat step.toNat (count.toNat-1) hw
  rw [←stop] at total
  simp only [slotCount,if_neg pos,Nat.zero_mul,Nat.add_zero,←stop,if_neg z]
  have bound := count.toNat_lt
  simp only [ge_iff_le,UInt64.le_iff_toNat_le]
  split
  · rw [if_neg (by omega)] at total
    omega
  · rw [if_pos (by omega)] at total
    rw [UInt64.toNat_add,UInt64.toNat_sub_of_le,UInt64.toNat_div,UInt64.toNat_div]
    · change (_ + 1) % (2^64) = _; omega
    · simpa only [UInt64.le_iff_toNat_le,UInt64.toNat_div] using lower

end Axis
end ViveProofs.Arithmetic
