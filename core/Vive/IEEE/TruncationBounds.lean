-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Truncation

namespace Vive.IEEE

/-- Removing the sign leaves an ordered encoding. A finite significand has
    at most one leading bit beyond the stored fraction. -/
theorem truncMagnitude_lt (p : Precision) (bits : Raw p) (k : Nat) (hk : k ≤ 63)
    (small : bits.toNat % 2^(p.width-1) < p.integerLimit k) :
    ∃ m e, decode p bits = .finite (decide (2^(p.width-1) ≤ bits.toNat)) m e ∧
      (m <<< e.toNat) >>> (-e).toNat < 2^k := by
  have format : 0 < p.unit ∧ 1 < p.bias ∧ p.bias.toNat + 63 ≤ p.special := by cases p <;> decide
  obtain ⟨pos, bias, special⟩ := format
  let exp := bits.toNat / p.unit % 2^p.exponentBits
  have top : exp < p.bias.toNat + k := by
    have h := (Nat.div_lt_iff_lt_mul pos).mpr small
    change bits.toNat % 2^(p.width-1) / p.unit < p.bias.toNat + k at h
    cases p <;> simp [exp,Precision.width,Precision.unit,Precision.exponentBits,Precision.fractionBits] at h ⊢ <;> omega
  have frac := Nat.mod_lt bits.toNat pos
  have decoded : ∃ m e, decode p bits = .finite (decide (2^(p.width-1) ≤ bits.toNat)) m e ∧
      m < 2 * p.unit ∧ p.fractionBits + 1 + e.toNat ≤ k + (-e).toNat := by
    have finite : exp ≠ p.special := by omega
    unfold decode
    dsimp only
    simp only [show bits.toNat / p.unit % 2^p.exponentBits = exp from rfl,
      beq_iff_eq, finite, ↓reduceIte]
    rw [show Int.ofNat exp = (exp : Int) from rfl]
    split <;> refine ⟨_, _, rfl, by omega, by omega⟩
  obtain ⟨m,e,eq,mantissa,scale⟩ := decoded
  refine ⟨m,e,eq,?_⟩
  rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.shiftLeft_eq]
  calc
    m * 2^e.toNat < (2 * p.unit) * 2^e.toNat := Nat.mul_lt_mul_of_pos_right mantissa (Nat.two_pow_pos _)
    _ = 2^(p.fractionBits + 1 + e.toNat) := by simp [Precision.unit, Nat.pow_add, Nat.mul_comm]
    _ ≤ 2^(k + (-e).toNat) := Nat.pow_le_pow_right (by decide) scale
    _ = _ := Nat.pow_add ..

/-- A proved sign extension discharges the same check as the modular offset test. -/
theorem signed32_offset_of_extended (w : UInt64)
    (eq : (w.toBitVec.setWidth 32).signExtend 64 = w.toBitVec) :
    (w.toNat + 2^31) % 2^64 < 2^32 := by
  have value := congrArg BitVec.toNat eq
  simp only [BitVec.signExtend,BitVec.toNat_ofInt,UInt64.toNat_toBitVec,BitVec.toInt] at value
  have := (w.toBitVec.setWidth 32).isLt
  omega

theorem fromInt32_signed (p : Precision) (w : UInt64)
    (fit : (w.toNat + 2^31) % 2^64 < 2^32) :
    let z := (w.toBitVec.setWidth 32).toInt
    fromInt32? p true w = some (pack p (z < 0) z.natAbs 1 0) := by
  let z := w.toBitVec.setWidth 32
  have eq : w.toBitVec.toInt = z.toInt := by
    have := w.toNat_lt
    simp only [z,BitVec.toInt,BitVec.toNat_setWidth,UInt64.toNat_toBitVec]
    omega
  have valid : fitsInt32 true z.toInt := by
    have := z.isLt
    simp only [fitsInt32, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, BitVec.toInt]
    constructor <;> omega
  simp only [fromInt32?,guard,eq,valid,ite_true]; rfl

theorem fromInt32_unsigned (p : Precision) (w : UInt64) (fit : w.toNat < 2^32) :
    fromInt32? p false w = some (ofWord p w) := by
  have eq : w.toBitVec.toInt = (w.toNat : Int) := by
    simp [BitVec.toInt, UInt64.toNat_toBitVec]; omega
  have valid : fitsInt32 false (w.toNat : Int) := by simp [fitsInt32]; omega
  simp [fromInt32?,guard,eq,valid,ofWord,show ¬ (w.toNat : Int) < 0 by omega]

theorem truncInt32_result (p : Precision) (bits : Raw p)
    (got : truncInt32? p signed bits = some w) :
    ∃ z, fitsInt32 signed z = true ∧ w.toBitVec = BitVec.ofInt 64 z := by
  cases eq : decode p bits <;> simp only [truncInt32?,eq] at got <;> try contradiction
  rename_i negative m e
  let q := (m <<< e.toNat) >>> (-e).toNat
  let z : Int := if negative then -(q : Int) else q
  change (guard (fitsInt32 signed z = true) >>= fun _ => some (UInt64.ofBitVec (BitVec.ofInt 64 z))) = some w at got
  by_cases valid : fitsInt32 signed z = true
  · simp [guard,valid] at got; subst w; exact ⟨z,valid,rfl⟩
  · simp [guard,valid] at got; contradiction

/-- A sufficient guard for native casts. Other inputs, including valid negative
    fractions for unsigned truncation, go through the full check. -/
theorem truncInt32_admitted (p : Precision) (bits : Raw p) (signed : Bool)
    (ok : if signed then bits.toNat % 2^(p.width-1) < p.integerLimit 31 ∨
        bits.toNat = 2^(p.width-1) + p.integerLimit 31 else bits.toNat < p.integerLimit 32) :
    (truncInt32? p signed bits).isSome := by
  cases signed with
  | false =>
    have pos : ¬ 2^(p.width-1) ≤ bits.toNat :=
      Nat.not_le.mpr (Nat.lt_of_lt_of_le ok (by cases p <;> decide))
    obtain ⟨m,e,decoded,bound⟩ := truncMagnitude_lt p bits 32 (by decide)
      (Nat.lt_of_le_of_lt (Nat.mod_le ..) ok)
    have valid : fitsInt32 false (↑((m <<< e.toNat) >>> (-e).toNat)) := by simp [fitsInt32]; omega
    simp [truncInt32?,decoded,pos,guard,valid]
  | true =>
    rcases ok with small|endpoint
    · obtain ⟨m,e,decoded,bound⟩ := truncMagnitude_lt p bits 31 (by decide) small
      let q := (m <<< e.toNat) >>> (-e).toNat
      change q < 2^31 at bound
      have valid : fitsInt32 true (if 2^(p.width-1) ≤ bits.toNat then -(q : Int) else q) := by
        generalize q = n at bound ⊢
        simp only [fitsInt32, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        constructor <;> omega
      simp [truncInt32?,decoded,guard,q] at valid ⊢
      simp [valid]
    · have exactBits : bits = BitVec.ofNat p.width (2^(p.width-1) + p.integerLimit 31) := by
        rw [← endpoint]; simp
      rw [exactBits]
      cases p <;> decide

end Vive.IEEE
