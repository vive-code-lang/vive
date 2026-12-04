-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Region.Matrix.Shape
import ViveProofs.Renderer.Views.Region.Window

/-!
# A compressed column window covers the next whole row

Assuming the preceding rows fit, the base of this row fits the
machine word. A successful backward-distance check rules out
wrapping between that base and the last column. The final byte
bound is therefore exactly the mathematical prefix extent.
-/

namespace ViveProofs.Renderer.Views.Region.Matrix

open Vive.C.Views.Region (Window)
open Vive.C.Views.Region.Matrix (Shape Size)

private theorem covers {a b : Nat} (hb : 0 < b) : a ≤ a*b := by
  simpa using Nat.mul_le_mul_left a hb

private theorem previous {w earlier last length : UInt64}
    (ok : (Window.linear w).allows earlier last length) : earlier.toNat ≤ last.toNat := by
  simp only [Window.linear,Window.allows,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,
    UInt64.lt_iff_toNat_lt,UInt64.toNat_div,UInt64.toNat_one,Nat.div_one] at ok
  omega

variable {w : UInt64} (pos : 0 < w.toNat) (b : Size) (i : UInt64)
include pos

theorem output_bound :
    (Shape.linear w).store b i ↔ (i.toNat+1)*w.toNat ≤ b.result.toNat := by
  have same : (Shape.linear w).store b i = (Window.linear w).allows 0 i b.result := by
    simp [Shape.store,Shape.linear,Window.linear,Window.allows,UInt64.lt_iff_toNat_lt]
  rw [same,allows_iff pos (by simp),Nat.succ_mul]

theorem input_bound (before : i.toNat*b.cols.toNat*w.toNat ≤ b.source.toNat) :
    (Shape.linear w).columns b i ↔ (i.toNat+1)*b.cols.toNat*w.toNat ≤ b.source.toNat := by
  unfold Shape.columns
  by_cases empty : b.cols = 0
  · simp [empty]
  have ok : 0 < b.cols := by
    rw [UInt64.lt_iff_toNat_lt]
    have nz : b.cols.toNat ≠ 0 := fun h => empty (UInt64.toNat_inj.mp h)
    simp; omega
  rw [if_pos ok]
  let base := i.toNat*b.cols.toNat
  let width := b.cols.toNat
  have gt : 0 < width := UInt64.lt_iff_toNat_lt.mp ok
  have right := UInt64.toNat_lt b.source
  have high := UInt64.toNat_lt b.cols
  have left := covers (a := base) pos
  change base*w.toNat ≤ b.source.toNat at before
  have within : base < 2^64 := by omega
  have index : (i*b.cols).toNat = base := by rw [UInt64.toNat_mul,Nat.mod_eq_of_lt within]
  have sub : (b.cols-1).toNat = width-1 := by
    rw [UInt64.toNat_sub_of_le b.cols 1 (UInt64.le_iff_toNat_le.mpr (by simp;omega))]
    rfl
  let n := base + (width-1)
  let last := i*b.cols+(b.cols-1)
  have raw : last.toNat = n % 2^64 := by rw [UInt64.toNat_add,index,sub]
  have count : (i.toNat+1)*b.cols.toNat = n+1 := by rw [Nat.succ_mul]; omega
  change (Window.linear w).allows (b.cols-1) last b.source ↔ _
  rw [count]
  by_cases h : n < 2^64
  · have noWrap : last.toNat = n := by rw [raw,Nat.mod_eq_of_lt h]
    rw [allows_iff pos (by rw [sub,noWrap]; omega),noWrap,Nat.succ_mul]
  · have len := covers (a := n+1) pos
    constructor
    · intro fits
      have prior := previous fits
      rw [sub,raw] at prior
      omega
    · omega

end ViveProofs.Renderer.Views.Region.Matrix
