-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Widen
import ViveProofs.Arithmetic.Floating.Bias

/-!
# The rounding grid for binary16

For a normal result the grid keeps 11 significant bits. Below the
smallest normal, the grid stays at 2⁻²⁴. Thus a source significand
is divided once by a power of two, whose exponent `places`
accounts for the precision difference and any subnormal offset.

`grid_scale` gives this spacing in terms of the original binary
scale. The range lemmas permit a significand carry from a subnormal
into the first normal and from each normal into the next binade,
including the carry to infinity at the top of the exponent range.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.IEEE (Precision)
open Floating (Fields Nearest roundBits roundBits_spec)

variable {p : Precision} {v : Fields}

def firstNormal (p : Precision) := p.bias.toNat - 14
def lastNormal (p : Precision) := p.bias.toNat + 15
def trim (p : Precision) := p.fractionBits - 10
def places (p : Precision) (v : Fields) := trim p + (firstNormal p - max 1 v.exponent)
def rounded (p : Precision) (v : Fields) := roundBits (Floating.significand p v) (places p v)

def quantized (p : Precision) (v : Fields) (q : Nat) : Fields :=
  ⟨v.negative, (v.exponent - firstNormal p) + q/1024, q%1024⟩

theorem trim_pos (p : Precision) : 0 < trim p := by cases p <;> decide
theorem places_pos (p : Precision) (v : Fields) : 0 < places p v := by
  have h := trim_pos p
  unfold places
  omega

theorem first_pos (p : Precision) : 1 < firstNormal p := by cases p <;> decide
theorem last_eq (p : Precision) : lastNormal p = firstNormal p + 29 := by cases p <;> decide
theorem last_lt (p : Precision) : lastNormal p < p.special := by cases p <;> decide
theorem unit_eq (p : Precision) : p.unit = 2^(trim p) * 1024 := by cases p <;> decide

theorem normal_places (h : firstNormal p ≤ v.exponent) : places p v = trim p := by unfold places; omega

theorem subnormal_places (h : v.exponent < firstNormal p) : trim p + 1 ≤ places p v := by
  have pos := first_pos p
  unfold places
  omega

/-- The physical value of a unit of the rounded integer is the
    larger of 2⁻²⁴ and the current binade's half-precision ULP. -/
theorem grid_scale (p : Precision) (v : Fields) :
    Floating.scale p v + places p v = max (-24) ((↑(max 1 v.exponent) : Int) - p.bias - 10) := by
  change (↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits +
    ((p.fractionBits - 10) + (p.bias.toNat - 14 - max 1 v.exponent) : Nat) = _
  have bias : 14 ≤ p.bias := by cases p <;> decide
  have width : 10 ≤ p.fractionBits := by cases p <;> decide
  omega

theorem rounded_spec (p : Precision) (v : Fields) : Nearest (Floating.significand p v) (2^(places p v)) (rounded p v) :=
  roundBits_spec _ (places_pos ..)

theorem sig_bound (h : Floating.Valid p v) : Floating.significand p v < p.unit * 2 := by
  have := h.2
  unfold Floating.significand
  split <;> omega

theorem rounded_le (h : Floating.Valid p v) : rounded p v ≤ 2048 := by
  have hi := sig_bound h
  have exp : trim p ≤ places p v := Nat.le_add_right ..
  have power := Nat.pow_le_pow_right (n := 2) (by decide) exp
  have unit := unit_eq p
  exact (rounded_spec p v).le (Nat.two_pow_pos _) (by omega)

theorem rounded_tiny (h : Floating.Valid p v) (low : v.exponent < firstNormal p) : rounded p v ≤ 1024 := by
  have hi := sig_bound h
  have power := Nat.pow_le_pow_right (n := 2) (by decide) (subnormal_places low)
  rw [Nat.pow_succ] at power
  have unit := unit_eq p
  exact (rounded_spec p v).le (Nat.two_pow_pos _) (by omega)

theorem rounded_normal (low : firstNormal p ≤ v.exponent) : 1024 ≤ rounded p v := by
  apply (rounded_spec p v).ge (Nat.two_pow_pos _)
  rw [normal_places low, ← unit_eq, Floating.significand, if_neg (by have := first_pos p; omega)]
  exact Nat.le_add_right ..

theorem quantized_valid (h : Floating.Valid p v) (finite : v.exponent ≤ lastNormal p) :
    valid (quantized p v (rounded p v)) := by
  change (v.exponent - firstNormal p) + rounded p v / 1024 ≤ 31 ∧ rounded p v % 1024 < 1024
  have bound := rounded_le h
  have last := last_eq p
  omega

end ViveProofs.Arithmetic.Binary16
