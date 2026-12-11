-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Optimization.BitDemand.Bits

/-! The carry mask covers precisely the bits through the highest observation. Truncation commutes with each modular arithmetic operation. -/
namespace ViveProofs.Optimization.BitDemand
open Vive.Core

open SSA.WordFacts (through)

export SSA.WordFacts (through_iff)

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
