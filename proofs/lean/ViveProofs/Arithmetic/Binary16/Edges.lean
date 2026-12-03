-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Binary16.Narrow
import ViveProofs.Arithmetic.Floating.Pattern

/-!
# Exact midpoint boundaries for binary16

The midpoint below the minimum subnormal is 2⁻²⁵, encoded in a
source with exponent `firstNormal − 11` and a zero fraction. The
overflow midpoint is 65520, half a target ULP below 2¹⁶. The
nearest-even cells include both of these endpoints. For either
source precision and either NaN policy, `zero_iff` and
`infinity_iff` identify exactly the encodings that select each
endpoint and preserve its sign.
-/

namespace ViveProofs.Arithmetic.Binary16

open Vive.IEEE (Precision)
open Floating (Fields Nearest roundBits roundBits_spec)

variable {p : Precision} {v : Fields}
open Floating (magnitude head_lt head_le)

def zero (s : Bool) : Fields := ⟨s, 0, 0⟩
def firstTie (p : Precision) := firstNormal p - 11
def halfway (p : Precision) := 2^(trim p - 1)
def lastTie (p : Precision) := (lastNormal p + 1)*p.unit - halfway p

theorem tie_pos (p : Precision) : 1 < firstTie p := by cases p <;> decide
theorem first_eq (p : Precision) : firstNormal p = firstTie p + 11 := by cases p <;> decide
theorem halfway_eq (p : Precision) : 2^(trim p) = 2*halfway p := by cases p <;> decide
theorem places_eq (p : Precision) : p.fractionBits = trim p + 10 := by cases p <;> decide

theorem rounded_zero (h : Floating.Valid p v) :
    rounded p v = 0 ↔ magnitude p v ≤ firstTie p * p.unit := by
  rw [rounded, Floating.roundBits_zero (places_pos ..), head_le h]
  have pos := tie_pos p
  have first := first_eq p
  have frac := places_eq p
  rcases Nat.lt_trichotomy v.exponent (firstTie p) with below | at_ | above
  · have large : p.fractionBits + 2 ≤ places p v := by unfold places; omega
    have exponent := Nat.pow_le_pow_right (n := 2) (by decide) large
    rw [Nat.pow_add] at exponent
    change p.unit * 4 ≤ 2^places p v at exponent
    have sig := sig_bound h
    omega
  · have gap : places p v = p.fractionBits + 1 := by unfold places; omega
    rw [gap, Nat.pow_succ, Floating.significand, if_neg (by omega)]
    change 2 * (p.unit + v.fraction) ≤ p.unit * 2 ↔ _
    omega
  · have small : places p v ≤ p.fractionBits := by unfold places; omega
    have power : 2^places p v ≤ p.unit := Nat.pow_le_pow_right (by decide) small
    have unit : 0 < p.unit := Nat.two_pow_pos _
    rw [Floating.significand, if_neg (by omega)]
    omega

theorem carry_iff (h : Floating.Valid p v) (lo : firstNormal p ≤ v.exponent) :
    rounded p v = 2048 ↔ p.unit ≤ v.fraction + halfway p := by
  rw [rounded, normal_places lo, Floating.roundBits_iff (trim_pos p), Floating.significand,
    if_neg (by have := first_pos p; omega)]
  have unit := unit_eq p
  have half := halfway_eq p
  have ok := h.2
  constructor
  · intro nearest
    have := nearest.lower
    omega
  · intro boundary
    constructor <;> omega

theorem last_edge (h : Floating.Valid p v) :
    lastTie p ≤ magnitude p v ↔
      lastNormal p < v.exponent ∨ v.exponent = lastNormal p ∧ p.unit ≤ v.fraction + halfway p := by
  unfold lastTie
  have half := halfway_eq p
  have value := unit_eq p
  have before := head_lt (k := lastNormal p) h
  have after_ := head_lt (k := lastNormal p + 1) h
  rw [Nat.add_mul, Nat.one_mul] at after_ ⊢
  by_cases edge : v.exponent = lastNormal p
  · rw [magnitude, edge]
    omega
  · omega

private theorem nan_fraction (h : Floating.Valid p v) (raw : Bool) : (nanFields p raw v).fraction ≠ 0 := by
  cases raw
  · change 512 ≠ 0
    decide
  · exact Nat.ne_of_gt (kept_bound h.2).1

theorem zero_iff (h : Floating.Valid p v) :
    target p raw v = zero v.negative ↔ magnitude p v ≤ firstTie p * p.unit := by
  rw [← rounded_zero h]
  have before : rounded p v = 0 → v.exponent < firstNormal p := by
    intro z
    by_cases low : v.exponent < firstNormal p
    · exact low
    have n := rounded_normal (p := p) (v := v) (by omega)
    omega
  have last := last_eq p
  have spec := last_lt p
  unfold target
  split
  · rename_i special
    have nonzero := nan_fraction h raw
    constructor
    · intro z
      rw [z] at nonzero
      exact False.elim (nonzero rfl)
    · intro z
      have := before z
      have := special.1
      omega
  split
  · simp only [zero, infinity, Fields.mk.injEq, Nat.reduceEqDiff, and_false, false_and, false_iff]
    intro z
    have := before z
    omega
  · simp only [zero, quantized, Fields.mk.injEq, true_and]
    omega

theorem infinity_iff (h : Floating.Valid p v) :
    target p raw v = infinity v.negative ↔ ¬ bad p v ∧ lastTie p ≤ magnitude p v := by
  rw [last_edge h]
  unfold target
  split
  · rename_i bad_
    have nonzero := nan_fraction h raw
    constructor
    · intro z
      rw [z] at nonzero
      exact False.elim (nonzero rfl)
    · exact fun b => False.elim (b.1 bad_)
  rename_i good
  split
  · rename_i big
    exact iff_of_true rfl ⟨good, Or.inl big⟩
  rename_i below
  have bound := rounded_le h
  have last := last_eq p
  simp only [infinity, quantized, Fields.mk.injEq, true_and, good, below, not_false_eq_true, false_or]
  by_cases top : v.exponent = lastNormal p
  · have tie := carry_iff h (by omega)
    omega
  · omega

theorem below_last (h : Floating.Valid p v) (m : magnitude p v < lastTie p) : v.exponent ≤ lastNormal p := by
  have := last_edge h
  omega

theorem above_first (h : Floating.Valid p v) (m : firstTie p * p.unit < magnitude p v) : firstTie p ≤ v.exponent := by
  have := head_lt (k := firstTie p) h
  omega

end ViveProofs.Arithmetic.Binary16
