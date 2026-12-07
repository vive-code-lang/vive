-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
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

end Axis
end ViveProofs.Arithmetic
