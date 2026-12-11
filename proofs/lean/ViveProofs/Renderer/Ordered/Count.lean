-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.IterationProof

/-! The guard establishes both the strict bound on admitted laps and
the first failing comparison in the original modular word arithmetic. -/

namespace Vive.C.Scalar.Ordered
open Core.IR Core.Loops

/-- The mathematical trip for a pretest of a forward unsigned induction.
    The control labels have no effect on the comparison or count. -/
def ascent (cmp : Cmp) (stride : UInt64) : Trip :=
  { (default : Trip) with relation := cmp.edge true, step := stride.toNat, phase := 0, postTest := false }

end Vive.C.Scalar.Ordered

namespace ViveProofs.Renderer.Ordered
open Vive.C.Scalar.Ordered Vive.Core.IR Vive.Core.Loops

variable {cmp : Cmp} {start limit stride : UInt64} {count k : Nat}

theorem lap_in_word (hit : (ascent cmp stride).count? start.toNat limit.toNat = some count)
    (bounded : k ≤ count) : start.toNat + k * stride.toNat < UInt64.size := by
  have last := (ascent cmp stride).last_in_word (k := count) hit rfl
  change 0 ≤ ↑start.toNat + 0 + (↑count:Int) * ↑stride.toNat ∧
    ↑start.toNat + 0 + (↑count:Int) * ↑stride.toNat < ↑UInt64.size at last
  rw [Int.add_zero, ← Int.natCast_mul, ← Int.natCast_add] at last
  have le := Nat.mul_le_mul_right stride.toNat bounded
  omega

theorem lap_value (fit : start.toNat + k * stride.toNat < UInt64.size) :
    (start + k.toUInt64 * stride).toNat = start.toNat + k * stride.toNat := by
  change start.toNat + k * stride.toNat < 2^64 at fit
  simp [UInt64.toNat_add,UInt64.toNat_mul,UInt64.toNat_ofNat,Nat.mod_mul_mod,
    Nat.add_mod_mod,Nat.mod_eq_of_lt fit]

private theorem holds {word : UInt64} (same : word.toNat = start.toNat + k * stride.toNat) :
    (ascent cmp stride).testHolds start.toNat limit.toNat k ↔ cmp.eval word limit = true := by
  unfold Trip.testHolds
  simp only [ascent,Int.add_zero, ← Int.natCast_mul, ← Int.natCast_add, ← same]
  cases cmp with
  | eq =>
    change ((word.toNat : Int) = limit.toNat) ↔ (word == limit) = true
    simp [← UInt64.toNat_inj]; omega
  | lt =>
    change ((word.toNat : Int) < limit.toNat) ↔ decide (word < limit) = true
    simp [UInt64.lt_iff_toNat_lt]
  | le =>
    change ((word.toNat : Int) ≤ limit.toNat) ↔ decide (word ≤ limit) = true
    simp [UInt64.le_iff_toNat_le]

theorem test_at (hit : (ascent cmp stride).count? start.toNat limit.toNat = some count)
    (bounded : k ≤ count) :
    cmp.eval (start + k.toUInt64 * stride) limit = decide (k < count) := by
  obtain ⟨j,last,inside,stop⟩ := (ascent cmp stride).count_visits hit
  change count = j at last
  subst j
  have same := holds (cmp := cmp) (limit := limit) (lap_value (lap_in_word hit bounded))
  by_cases before : k < count
  · simp [before,same.mp (inside k before)]
  · have finish : k = count := by omega
    subst k
    simp [Bool.eq_false_iff.mpr (mt same.mpr stop)]

end ViveProofs.Renderer.Ordered
