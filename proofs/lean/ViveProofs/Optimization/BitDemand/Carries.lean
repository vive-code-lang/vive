-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Bits

/-! The carry mask covers precisely the bits through the highest observation. Truncation commutes with each modular arithmetic operation. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open SSA.WordFacts (through)

private def Spread (seed mask : UInt64) (count : Nat) :=
  ∀ i, bit mask i ↔ ∃ j, bit seed j ∧ i ≤ j ∧ j < i + count

private theorem start (m : UInt64) : Spread m m 1 := by
  intro i
  constructor
  · exact fun h => ⟨i,h,by omega,by omega⟩
  · rintro ⟨j,h,low,high⟩
    have : i = j := by omega
    simpa [this]

private theorem Spread.double (s : Spread seed mask n) (small : n < 64) :
    Spread seed (mask ||| (mask >>> n.toUInt64)) (n*2) := by
  have count : n.toUInt64.toNat % 64 = n := by simp; omega
  intro i
  simp only [bor,shr,count,Bool.or_eq_true,s i,s (n+i)]
  constructor
  · rintro (⟨j,h,a,b⟩ | ⟨j,h,a,b⟩) <;> exact ⟨j,h,by omega,by omega⟩
  · rintro ⟨j,h,a,b⟩
    by_cases early : j < i+n
    · exact .inl ⟨j,h,a,early⟩
    · exact .inr ⟨j,h,by omega,by omega⟩

private theorem filled (m : UInt64) : Spread m (through m) 64 := by
  have p := start m
  repeat' first | exact p | replace p := p.double (by decide)

theorem through_iff : bit (through m) i ↔ ∃ j, bit m j ∧ i ≤ j := by
  rw [filled m i]
  constructor
  · rintro ⟨j,h,p,_⟩; exact ⟨j,h,p⟩
  · rintro ⟨j,h,p⟩; exact ⟨j,h,p,by have := inside h; omega⟩

private def low (k : Nat) (x : UInt64) := BitVec.setWidth k x.toBitVec

private theorem truncate (h : Agrees (through m) x y) (hit : bit m i) : low (i+1) x = low (i+1) y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have same := h.at (through_iff.mpr ⟨i,hit,show j ≤ i by omega⟩)
  simpa [low,BitVec.getLsbD_setWidth,bit,hj] using same

private theorem subtract (a b : BitVec 64) (h : k ≤ 64) :
    BitVec.setWidth k (a-b) = BitVec.setWidth k a - BitVec.setWidth k b := by
  apply BitVec.eq_sub_iff_add_eq.mpr
  rw [←BitVec.setWidth_add _ _ h,BitVec.eq_sub_iff_add_eq.mp (show a-b=a-b from rfl)]

private def Truncated (op : UInt64 → UInt64 → UInt64) (f : ∀ {k}, BitVec k → BitVec k → BitVec k) :=
  ∀ {k}, k ≤ 64 → ∀ a b, low k (op a b) = f (low k a) (low k b)

variable (lhs : Agrees (through m) a x) (rhs : Agrees (through m) b y)
include lhs rhs

private theorem arithmetic (same : Truncated op @f) : Agrees m (op a b) (op x y) := by
  apply agrees
  intro i hi
  have small : i+1 ≤ 64 := inside hi
  have eq : low (i+1) (op a b) = low (i+1) (op x y) := by
    rw [same small,same small,truncate lhs hi,truncate rhs hi]
  simpa [low,BitVec.getLsbD_setWidth,bit] using congrArg (·.getLsbD i) eq

theorem Agrees.add : Agrees m (a+b) (x+y) :=
  arithmetic lhs rhs (f := (·+·)) (fun h i j => BitVec.setWidth_add i.toBitVec j.toBitVec h)

theorem Agrees.sub : Agrees m (a-b) (x-y) :=
  arithmetic lhs rhs (f := (·-·)) (fun h i j => subtract i.toBitVec j.toBitVec h)

theorem Agrees.mul : Agrees m (a*b) (x*y) :=
  arithmetic lhs rhs (f := (·*·)) (fun h i j => BitVec.setWidth_mul i.toBitVec j.toBitVec h)

end ViveProofs.Optimization.BitDemand
