-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Ambient.Result
import ViveProofs.Arithmetic.Floating.Conversion

/-!
# Rounding a floating operand to an integral floating value

The integral coefficient uses the ambient direction at grid spacing
one. For an operand whose scale is nonnegative the coefficient is
already integral. For a fractional scale the rounded coefficient
fits within the original precision. Re-encoding the selected integer
therefore preserves its exact magnitude and sign, including negative
zero. The field representation is unique.
-/

namespace ViveProofs.Arithmetic.Ambient

open Vive.IEEE Floating

def RepresentsInteger (p : Precision) (s : Bool) (q : Nat) (raw : Raw p) :=
  ∃ n t, decode p raw = .finite s n t ∧ Same q 1 0 n 1 t

theorem RepresentsInteger.packed (h : RepresentsInteger p s q x) : pack p s q 1 0 = x := by
  obtain ⟨_,_,dec,same⟩ := h
  rw [same.pack_eq Nat.zero_lt_one Nat.zero_lt_one, pack_decoded dec]

private theorem small_integer (bound : q < 2*p.unit) : RepresentsInteger p s q (pack p s q 1 0) := by
  obtain ⟨n,t,dec,exact⟩ := decode_pack_small_nat p s bound
  exact ⟨n,t,dec,by simpa [Same] using exact⟩

private theorem integral_scale (s : 0 ≤ t) : scaled dir n 1 t = n * 2^t.toNat := by
  apply scaled_exact Nat.zero_lt_one
  simp [show (-t).toNat = 0 by omega]

private theorem small_scale (s : t < 0) : scaled dir n 1 t ≤ n := by
  have c := (scaled_iff (dir := dir) (n := n) (shift := t) Nat.zero_lt_one).mp rfl
  have pos := Nat.two_pow_pos (-t).toNat
  apply Cell.le c (by omega)
  simp only [show t.toNat = 0 by omega, Nat.pow_zero, Nat.mul_one, Nat.one_mul]
  exact Nat.le_mul_of_pos_left n pos

/-- Every selected integral coefficient is exactly representable. -/
theorem integral_exact (f : Finite p n t) :
    RepresentsInteger p s (scaled dir n 1 t) (pack p s (scaled dir n 1 t) 1 0) := by
  by_cases high : 0 ≤ t
  · rw [integral_scale high]
    have same : Same (n*2^t.toNat) 1 0 n 1 t := by simp [Same, show (-t).toNat = 0 by omega]
    rw [same.pack_eq Nat.zero_lt_one Nat.zero_lt_one]
    exact ⟨n,t,f.decode_pack,same⟩
  · exact small_integer (Nat.lt_of_le_of_lt (small_scale (by omega)) f.fits)

def integralBits (p : Precision) (mode : Mode) (s : Bool) (n : Nat) (t : Int) :=
  pack p s (scaled (modeDirection mode s) n 1 t) 1 0

def IntegralBits (p : Precision) (mode : Mode) (s : Bool) (n : Nat) (t : Int) (raw : Raw p) :=
  ∃ q, ScaledCell (modeDirection mode s) n 1 t q ∧ RepresentsInteger p s q raw

theorem integralBits_iff (f : Finite p n t) :
    integralBits p mode s n t = raw ↔ IntegralBits p mode s n t raw := by
  constructor
  · rintro rfl
    exact ⟨_,(scaled_iff Nat.zero_lt_one).mp rfl,integral_exact f⟩
  · rintro ⟨q,c,eq⟩
    rw [integralBits, (scaled_iff Nat.zero_lt_one).mpr c, eq.packed]

def rint (p : Precision) (mode : Mode) (x : Raw p) :=
  match decode p x with
  | .finite s n t => integralBits p mode s n t
  | .infinity s => infinity p s
  | .nan .. => quietNaN p

def RintResult (p : Precision) (mode : Mode) (x raw : Raw p) :=
  match decode p x with
  | .finite s n t => IntegralBits p mode s n t raw
  | .infinity s => raw = infinity p s
  | .nan .. => raw = quietNaN p

def RintAccepts (p : Precision) (mode : Mode) (x raw : Raw p) :=
  (IsNaN p x ∧ Quiet p raw) ∨ (¬ IsNaN p x ∧ RintResult p mode x raw)

theorem rint_iff (p : Precision) (mode : Mode) (x raw : Raw p) :
    rint p mode x = raw ↔ RintResult p mode x raw := by
  unfold rint RintResult
  cases h : decode p x <;> first | exact eq_comm | exact integralBits_iff (finite_of_decode h)

theorem rint_nan (p : Precision) (mode : Mode) (x : Raw p) : IsNaN p (rint p mode x) ↔ IsNaN p x := by
  simp only [← nan_iff, rint]
  cases h : decode p x with
  | finite s n t =>
    obtain ⟨_,_,eq,_⟩ := integral_exact (dir := modeDirection mode s) (s := s) (finite_of_decode h)
    simp [integralBits,eq,Number.isNaN]
  | infinity => simp [decode_infinity, Number.isNaN]
  | nan => simp [decode_canonical, Number.isNaN]

theorem rint_permits (p : Precision) (mode : Mode) (x raw : Raw p) :
    agrees p (rint p mode x) raw ↔ RintAccepts p mode x raw := by
  rw [agrees_iff, Admits, rint_nan, rint_iff]
  rfl

theorem rint_integer (mode : Mode) (integer : RepresentsInteger p s q x) : rint p mode x = x := by
  obtain ⟨n,t,dec,same⟩ := integer
  have eq : n*2^t.toNat = 1*2^(-t).toNat*q := by simpa [Same,Nat.mul_comm] using same.symm
  rw [rint, dec]
  change pack p s (scaled _ _ _ _) 1 0 = _
  rw [scaled_exact Nat.zero_lt_one eq, same.pack_eq Nat.zero_lt_one Nat.zero_lt_one, pack_decoded dec]

theorem rint_idempotent (p : Precision) (first second : Mode) (x : Raw p) :
    rint p second (rint p first x) = rint p first x := by
  cases h : decode p x with
  | finite s n t =>
    have eq : rint p first x = integralBits p first s n t := by rw [rint,h]
    rw [eq]
    exact rint_integer second (integral_exact (finite_of_decode h))
  | infinity => simp [rint,h,decode_infinity]
  | nan => simp [rint,h,decode_canonical]

end ViveProofs.Arithmetic.Ambient
