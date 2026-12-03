-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.ExactGrid
import ViveProofs.Arithmetic.Floating.Magnitude

/-!
# Finite values and precision conversion

`Finite` describes the possible decoded significands and scales. The
minimum scale admits zero and subnormals. Higher scales require the
implicit leading bit. Every such pair survives packing and decoding
with both fields intact.

`widen_exact` proves that widening a finite value preserves its sign
and exact dyadic magnitude. Converting back to the source precision
recovers its original bits, including negative zero. Infinities also
survive. Each incoming NaN becomes the canonical quiet NaN.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

/-- Bounds on the normalized coefficient and scale of a finite value. -/
structure Finite (p : Precision) (n : Nat) (t : Int) : Prop where
  fits : n < 2 * p.unit
  low : 1 - p.bias - p.fractionBits ≤ t
  high : t ≤ p.bias - p.fractionBits
  lead : t = 1 - p.bias - p.fractionBits ∨ p.unit ≤ n

theorem finite_of_decode (h : decode p a = .finite s n t) : Finite p n t := by
  obtain ⟨v, ⟨_, frac⟩, _, h⟩ := (decode_iff ..).mp h
  have bias := special_bias p
  unfold value at h
  split at h
  · obtain ⟨_, mant, exp⟩ := Number.finite.inj h
    change (↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits = t at exp
    unfold significand at mant
    have pos := bias_pos p
    constructor <;> split at mant <;> omega
  · split at h <;> contradiction

theorem Finite.grid (f : Finite p n t) : Grid p n 1 t (t + p.fractionBits) := by
  obtain ⟨fits, low, _, lead⟩ := f
  have eq (k : Nat) : Below n 1 (k : Int) ↔ n < 2 ^ k := by
    have z : (-(k : Int)).toNat = 0 := by omega
    simp [Below, z]
  refine ⟨by omega, ?_, ?_⟩
  · rw [show t + p.fractionBits - t = (p.fractionBits : Int) by omega, eq]
    change _ ∨ ¬ n < p.unit
    omega
  · rw [show t + p.fractionBits + 1 - t = (↑(p.fractionBits + 1) : Int) by omega, eq]
    simpa [Precision.unit, Nat.pow_succ, Nat.mul_comm] using fits

theorem Finite.decode_pack (f : Finite p n t) : decode p (pack p s n 1 t) = .finite s n t := by
  by_cases zero : n = 0
  · subst n
    have := unit_pos p
    have low := f.lead
    rw [show t = 1 - p.bias - p.fractionBits by omega]
    exact decode_zero p s
  have shift : gridShift p t (t + p.fractionBits) = 0 := by unfold gridShift; omega
  have hi := f.high
  simpa using f.grid.decode_exact (s := s) (q := n) (Nat.pos_of_ne_zero zero)
    Nat.zero_lt_one (by omega) (by simp [shift])

theorem finite_iff (p : Precision) (s : Bool) (n : Nat) (t : Int) :
    (∃ a, decode p a = .finite s n t) ↔ Finite p n t :=
  ⟨fun ⟨_, h⟩ => finite_of_decode h, fun h => ⟨_, h.decode_pack⟩⟩

theorem pack_decoded (h : decode p a = .finite s n t) : pack p s n 1 t = a :=
  decode_inj ((finite_of_decode h).decode_pack.trans h.symm)

theorem convert_self (p : Precision) (a : Raw p) :
    convert p p a = if (decode p a).isNaN then quietNaN p else a := by
  unfold convert
  cases h : decode p a with
  | finite s n t => exact pack_decoded h
  | infinity s => exact decode_inj ((decode_infinity p s).trans h.symm)
  | nan => rfl

variable {src dst : Precision}

/-- Every encoded finite input remains exactly representable in a
    format with at least as many fraction bits. -/
theorem widen_exact (wide : src.fractionBits ≤ dst.fractionBits)
    (h : decode src a = .finite s n t) :
    ∃ m k, decode dst (convert src dst a) = .finite s m k ∧ Same n 1 t m 1 k := by
  have mono : src.bias ≤ dst.bias ∧ src.unit ≤ dst.unit := by
    cases src <;> cases dst <;> first | decide | contradiction
  obtain ⟨fits, low, high, _⟩ := finite_of_decode h
  have limit := log2_unit_bound fits
  simp only [convert, h, finish, Same, Nat.mul_one]
  exact decode_pack_small dst s (by omega) (by omega) (by omega)

/-- Widening and converting back preserves every non-NaN bit pattern. -/
theorem convert_roundtrip (wide : src.fractionBits ≤ dst.fractionBits) (a : Raw src) :
    convert dst src (convert src dst a) = if (decode src a).isNaN then quietNaN src else a := by
  rw [← convert_self]
  change finish src (decode dst (convert src dst a)) = finish src (decode src a)
  cases h : decode src a with
  | finite s n t =>
    obtain ⟨m, k, value, same⟩ := widen_exact wide h
    rw [value]
    exact same.symm.pack_eq Nat.zero_lt_one Nat.zero_lt_one
  | infinity => simp [convert, h, finish, decode_infinity]
  | nan => simp [convert, h, finish, decode_canonical]

end ViveProofs.Arithmetic.Floating
