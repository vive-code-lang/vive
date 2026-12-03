-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Fields

namespace Vive.ByteOrder
open Core Core.Reference

/-- Compare bytes in address order, stopping at the first unequal byte. -/
def firstLess (a b : Fin 8 → UInt8) : Bool :=
  ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).foldr
    (fun i rest => decide (a i < b i) || (decide (a i = b i) && rest)) false

private def lane (w : UInt64) (i : Fin 8) : UInt8 :=
  (w >>> (ByteLayout.u64be.shiftAt i.val).toUInt64).toUInt8

private theorem laneNat (w s : UInt64) :
    (w >>> s).toUInt8.toNat = (w.toNat / 2 ^ (s.toNat % 64)) % 256 := by
  rw [← Nat.shiftRight_eq_div_pow]
  rfl

/-- Compare base-256 digits, visiting the high digits before the low byte. -/
private def digitsLess : Nat → Nat → Nat → Bool → Bool
  | 0, _, _, tie => tie
  | n+1, a, b, tie => digitsLess n (a / 256) (b / 256)
      (decide (a % 256 < b % 256) || (decide (a % 256 = b % 256) && tie))

private theorem digitsLess_order {n a b : Nat} (ha : a < 256^n) (hb : b < 256^n) (tie : Bool) :
    digitsLess n a b tie = (decide (a < b) || (decide (a = b) && tie)) := by
  induction n generalizing a b tie with
  | zero =>
    have a0 : a = 0 := by simpa using ha
    have b0 : b = 0 := by simpa using hb
    simp [a0, b0, digitsLess]
  | succ n ih =>
    have qa : a / 256 < 256^n :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using ha)
    have qb : b / 256 < 256^n :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by simpa [Nat.pow_succ] using hb)
    rw [digitsLess, ih qa qb]
    cases tie <;> rw [Bool.eq_iff_iff] <;>
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true,
        and_false, and_true, or_false, and_self, iff_true, true_and] <;> omega

private theorem word_order (a b : UInt64) :
    decide (a < b) = firstLess (lane a) (lane b) := by
  have whole := digitsLess_order (n := 8) (a := a.toNat) (b := b.toNat) a.toNat_lt b.toNat_lt false
  simp only [Bool.and_false, Bool.or_false] at whole
  simp only [UInt64.lt_iff_toNat_lt]
  rw [← whole]
  change digitsLess 8 a.toNat b.toNat false = ([56, 48, 40, 32, 24, 16, 8, 0] : List UInt64).foldr
    (fun shift rest => decide ((a >>> shift).toUInt8 < (b >>> shift).toUInt8) ||
      (decide ((a >>> shift).toUInt8 = (b >>> shift).toUInt8) && rest)) false
  simp only [digitsLess, List.foldr, UInt8.lt_iff_toNat_lt, ← UInt8.toNat_inj, laneNat,
    UInt64.reduceToNat, Nat.reduceMod, Nat.reducePow, Nat.div_one, Nat.div_div_eq_div_mul, Nat.reduceMul]

/-- Compare two actual reference word reads with the original eight addressed bytes. -/
theorem read_order (a b : ByteView) (m : Memory) (i j : Nat) :
    decide (a.wordAt m i .u64be < b.wordAt m j .u64be) =
    firstLess (fun k => m.regions[a.region]![a.start + i + k.val]!)
              (fun k => m.regions[b.region]![b.start + j + k.val]!) := by
  rw [word_order]
  congr 1 <;> funext k
  · exact Core.CopyBytes.lane_roundtrip a m i k .u64be k.isLt
  · exact Core.CopyBytes.lane_roundtrip b m j k .u64be k.isLt

/-- Both cursor advances preserve bounds whenever the stride fits the remaining length. -/
theorem bounded_step {i n stride : UInt64} (within : i ≤ n) (room : stride ≤ n - i) :
    (i + stride).toNat = i.toNat + stride.toNat ∧ i.toNat + stride.toNat ≤ n.toNat := by
  have room' : stride.toNat ≤ n.toNat - i.toNat := by
    simpa [UInt64.toNat_sub_of_le n i within] using UInt64.le_iff_toNat_le.mp room
  have initial := UInt64.le_iff_toNat_le.mp within
  have fits := UInt64.toNat_lt n
  have small : i.toNat + stride.toNat < 2^64 := by omega
  exact ⟨by simp [UInt64.toNat_add, Nat.mod_eq_of_lt small], by omega⟩

end Vive.ByteOrder
