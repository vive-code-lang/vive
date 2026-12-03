-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Packed.Meaning

/-!
# Packed lanes in the Core evaluator

Core constructs a word with shifts and bitwise OR, or accumulates a
wrapping reduction. The fold proof identifies each prefix with its
positional sum or reduced sum. It uses the field width bound to show
that the next write occupies bits above the accumulated prefix.
-/

namespace ViveProofs.Arithmetic.Packed
open Vive.Core.IR

private theorem fold_meaning (op : LaneOp) (width : LaneWidth) (a b : Nat)
    (step : UInt64 → Nat → UInt64)
    (each : ∀ i, i < 64 / width.bits → ∀ acc,
      (step acc i).toNat =
        if reduces op then (acc.toNat + term op width.bits a b i) % 2 ^ 64
        else acc.toNat ||| (term op width.bits a b i * 2 ^ (i * width.bits))) :
    ((List.range (64 / width.bits)).foldl step 0).toNat = meaning op width a b := by
  let k := width.bits
  let f := term op k a b
  have partialSum (n : Nat) (hn : n ≤ 64 / k) :
      ((List.range n).foldl step 0).toNat =
        if reduces op then ((List.range n).map f).sum % 2 ^ 64 else assemble k f n := by
    induction n with
    | zero => simp [assemble]
    | succ n ih =>
      have one := each n hn
      change ∀ acc, (step acc n).toNat =
        if reduces op then (acc.toNat + f n) % 2 ^ 64 else acc.toNat ||| (f n * 2 ^ (n * k)) at one
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        one, ih (Nat.le_of_lt hn), assemble_succ]
      cases packed : reduces op
      · have lower := assemble_lt k f n (term_lt packed k a b)
        simpa [Nat.mul_comm, Nat.add_comm, Nat.or_comm] using
          (Nat.two_pow_add_eq_or_of_lt lower (f n)).symm
      · simp [sum_snoc]
  exact partialSum (64 / k) (Nat.le_refl _)

private theorem offset_lt {w : LaneWidth} (hi : i < 64 / w.bits) :
    i * w.bits < 64 ∧ (i + 1) * w.bits ≤ 64 := by
  cases w <;> simp [LaneWidth.bits] at hi ⊢ <;> omega

private theorem offset_eq {w : LaneWidth} (hi : i < 64 / w.bits) :
    (i * w.bits).toUInt64.toNat % 64 = i * w.bits := by
  have := (offset_lt hi).1
  simp
  omega

private theorem mask_eq (w : LaneWidth) :
    (1 <<< w.bits.toUInt64 - 1 : UInt64).toNat = 2 ^ w.bits - 1 := by
  cases w <;> decide

private theorem low_eq (w : LaneWidth) (x : UInt64) :
    (x &&& (1 <<< w.bits.toUInt64 - 1)).toNat = x.toNat % 2 ^ w.bits := by
  rw [UInt64.toNat_and, mask_eq, Nat.and_two_pow_sub_one_eq_mod]

private theorem read_eq (x : UInt64) {w : LaneWidth} (hi : i < 64 / w.bits) :
    (x >>> (i * w.bits).toUInt64 &&& (1 <<< w.bits.toUInt64 - 1)).toNat =
      field w.bits x.toNat i := by
  rw [low_eq, UInt64.toNat_shiftRight, offset_eq hi, Nat.shiftRight_eq_div_pow, field]

private theorem place_eq (x : UInt64) {w : LaneWidth} (hi : i < 64 / w.bits) :
    ((x &&& (1 <<< w.bits.toUInt64 - 1)) <<< (i * w.bits).toUInt64).toNat =
      x.toNat % 2 ^ w.bits * 2 ^ (i * w.bits) := by
  rw [UInt64.toNat_shiftLeft, low_eq, offset_eq hi, Nat.shiftLeft_eq, Nat.mod_eq_of_lt]
  calc
    _ < 2 ^ w.bits * 2 ^ (i * w.bits) := Nat.mul_lt_mul_of_pos_right
      (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
    _ = 2 ^ ((i + 1) * w.bits) := by rw [Nat.add_mul, Nat.one_mul, Nat.pow_add, Nat.mul_comm]
    _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (offset_lt hi).2

private theorem low_mod (w : LaneWidth) (n : Nat) : n % 2 ^ 64 % 2 ^ w.bits = n % 2 ^ w.bits := by
  apply Nat.mod_mod_of_dvd
  cases w <;> decide

private theorem toNat_min (x y : UInt64) : (min x y).toNat = min x.toNat y.toNat := by
  change (ite (x ≤ y) x y).toNat = _
  simp only [Nat.min_def, UInt64.le_iff_toNat_le]
  split <;> rfl

private theorem toNat_max (x y : UInt64) : (max x y).toNat = max x.toNat y.toNat := by
  change (ite (x ≤ y) y x).toNat = _
  simp only [Nat.max_def, UInt64.le_iff_toNat_le]
  split <;> rfl

private theorem toNat_subSat (x y : UInt64) :
    (if x < y then 0 else x - y).toNat = x.toNat - y.toNat := by
  split
  · rename_i h
    rw [UInt64.lt_iff_toNat_lt] at h
    simp [Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  · rename_i h
    exact UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h)

private theorem toNat_absdiff (x y : UInt64) :
    (if x < y then y - x else x - y).toNat = max x.toNat y.toNat - min x.toNat y.toNat := by
  split
  · rename_i h
    have le : x.toNat ≤ y.toNat := Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp h)
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr le)]
    omega
  · rename_i h
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h)]
    rw [UInt64.lt_iff_toNat_lt] at h
    omega

private theorem sub_mod (w : LaneWidth) (x y : Nat) (bound : y < 2 ^ w.bits) :
    (2 ^ 64 - y + x) % 2 ^ w.bits = (2 ^ w.bits + x - y) % 2 ^ w.bits := by
  cases w <;> simp [LaneWidth.bits] at bound ⊢ <;> omega

private theorem width_shift (w : LaneWidth) (y : UInt64) :
    (y % w.bits.toUInt64).toNat % 64 = y.toNat % w.bits := by
  cases w <;> simp [LaneWidth.bits, UInt64.toNat_mod] <;> omega

private theorem even (w : LaneWidth) : 64 / w.bits % 2 = 0 := by cases w <;> decide

private theorem field_small (w : LaneWidth) (n i : Nat) : field w.bits n i < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (field_lt ..) (by cases w <;> decide)

/-- Every packed opcode implements its natural-number meaning, including
    all product bits in a dot product and both unsigned mean roundings. -/
theorem eval_eq (op : LaneOp) (width : LaneWidth) (a b : UInt64) :
    (op.eval width a b).toNat = meaning op width a.toNat b.toNat := by
  cases op <;>
    simp +decide only [LaneOp.eval, Std.Range.forIn_eq_forIn_range', Std.Range.size,
      Nat.sub_zero, Nat.add_sub_cancel, Nat.div_one, ← List.range_eq_range', Bool.false_eq_true,
      ↓reduceIte, pure_bind, bind_pure, List.forIn_pure_yield_eq_foldl] <;>
    apply fold_meaning <;> intro i hi acc <;>
    simp only [term, reduces, Bool.false_eq_true, ↓reduceIte, UInt64.toNat_or, place_eq _ hi,
      toNat_min, toNat_max, toNat_subSat, toNat_absdiff, mask_eq,
      UInt64.toNat_add, UInt64.toNat_mul, read_eq _ hi,
      low_mod, Nat.add_mod_mod] <;> congr 2
  case sub =>
    rw [UInt64.toNat_sub, low_mod, read_eq _ hi, read_eq _ hi, sub_mod width _ _ (field_lt ..)]
  case addSat | avg | avgUp =>
    have x := field_small width a.toNat i
    have y := field_small width b.toNat i
    have h : field width.bits a.toNat i + field width.bits b.toNat i < 2 ^ 64 := by omega
    have h' : field width.bits a.toNat i + field width.bits b.toNat i + 1 < 2 ^ 64 := by omega
    simp only [UInt64.toNat_shiftRight, UInt64.toNat_add, UInt64.toNat_one,
      Nat.shiftRight_eq_div_pow, show 2 ^ (1 % 64) = 2 from rfl,
      read_eq _ hi, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h']
    apply Nat.mod_eq_of_lt
    have := field_lt width.bits a.toNat i
    have := field_lt width.bits b.toNat i
    omega
  case subSat | min | max | absdiff =>
    apply Nat.mod_eq_of_lt
    have := field_lt width.bits a.toNat i
    have := field_lt width.bits b.toNat i
    omega
  case shl =>
    simp only [UInt64.toNat_shiftLeft, Nat.shiftLeft_eq, low_mod, width_shift, read_eq _ hi]
  case shr =>
    rw [UInt64.toNat_shiftRight, width_shift, read_eq _ hi, Nat.shiftRight_eq_div_pow]
    exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (field_lt ..))
  case splat => simp [field]
  case widenLo =>
    have half : i / 2 < 64 / width.bits := by omega
    by_cases low : i % 2 = 0 <;>
      simp only [beq_iff_eq, low, ↓reduceIte, UInt64.toNat_zero, Nat.zero_mod,
        read_eq _ half, Nat.mod_eq_of_lt (field_lt ..)]
  case widenHi =>
    have := even width
    have same : (i + 64 / width.bits) / 2 = 64 / width.bits / 2 + i / 2 := by omega
    have half : 64 / width.bits / 2 + i / 2 < 64 / width.bits := by omega
    by_cases low : i % 2 = 0 <;>
      simp only [beq_iff_eq, low, ↓reduceIte, UInt64.toNat_zero, Nat.zero_mod,
        same, read_eq _ half, Nat.mod_eq_of_lt (field_lt ..)]
  case pack =>
    have := even width
    by_cases low : i < 64 / width.bits / 2
    · have left : 2 * i < 64 / width.bits := by omega
      simp only [low, ↓reduceIte, read_eq _ left, Nat.mod_eq_of_lt (field_lt ..)]
    · have same : 2 * i - 64 / width.bits = 2 * (i - 64 / width.bits / 2) := by omega
      have right : 2 * (i - 64 / width.bits / 2) < 64 / width.bits := by omega
      simp only [low, same, ↓reduceIte, read_eq _ right, Nat.mod_eq_of_lt (field_lt ..)]

/-- Reading one field of any fieldwise result gives the specified digit. -/
theorem eval_field (op : LaneOp) (width : LaneWidth) (a b : UInt64) (i : Nat)
    (packed : reduces op = false) (inside : i < 64 / width.bits) :
    field width.bits (op.eval width a b).toNat i = term op width.bits a.toNat b.toNat i := by
  rw [eval_eq]
  simp only [meaning, packed, Bool.false_eq_true, ↓reduceIte]
  exact field_assemble _ _ _ _ inside (term_lt packed _ _ _)

/-- Reduction preserves all terms until the final word-sized wrap. -/
theorem eval_reduction (op : LaneOp) (width : LaneWidth) (a b : UInt64)
    (reduction : reduces op) :
    (op.eval width a b).toNat =
      ((List.range (64 / width.bits)).map (term op width.bits a.toNat b.toNat)).sum % 2 ^ 64 := by
  rw [eval_eq]
  simp only [meaning, reduction, ↓reduceIte]

end ViveProofs.Arithmetic.Packed
