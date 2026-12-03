-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Encoding

/-!
# VC-007 · Sign and NaN observations

Negation inverts just the sign bit. The bitwise operation applies to
every encoding, including signed zeros and signaling NaNs. For
arithmetic, `agrees_iff` characterizes the choice of quiet NaN bits
and requires an exact encoding at all other results.
-/

namespace ViveProofs.Arithmetic.Floating
open Vive.IEEE

private theorem set_bit (n k : Nat) (low : n < 2 ^ k) :
    n ^^^ 2 ^ k = 2 ^ k + n := by
  have decomp := Nat.mod_add_div (n ^^^ 2 ^ k) (2 ^ k)
  simp only [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_eq_of_lt low, Nat.mod_self,
    Nat.div_eq_of_lt low, Nat.div_self (Nat.two_pow_pos k), Nat.xor_zero,
    Nat.zero_xor, Nat.mul_one] at decomp
  exact decomp.symm.trans (Nat.add_comm ..)

private theorem toggle (k n : Nat) (low : n < 2 ^ k) (sign : Bool) :
    ((if sign then 2 ^ k else 0) + n) ^^^ 2 ^ k = (if !sign then 2 ^ k else 0) + n := by
  cases sign <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
  · exact set_bit n k low
  · rw [← set_bit n k low, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

def Fields.negated (v : Fields) : Fields := {v with negative := !v.negative}

private theorem payload_lt (valid : Valid p v) :
    v.exponent * p.unit + v.fraction < signWeight p := by
  cases p <;>
    simp [Valid, signWeight, Precision.special, Precision.unit, Precision.width,
      Precision.exponentBits, Precision.fractionBits] at valid ⊢ <;> omega

theorem negate_encode (valid : Valid p v) : negate p (encode p v) = encode p v.negated := by
  have sign_lt : 2 ^ (p.width - 1) < 2 ^ p.width := by cases p <;> decide
  have negated : Valid p v.negated := valid
  apply BitVec.eq_of_toNat_eq
  rw [negate, BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt sign_lt,
    encoded_nat valid, encoded_nat negated]
  simp only [encoding, Fields.negated, Nat.add_assoc]
  exact toggle _ _ (payload_lt valid) _

/-- Negation flips the sign bit of every representation, including each
    quiet or signaling NaN. It preserves the entire exponent and fraction. -/
theorem unpack_negate (p : Precision) (raw : Raw p) :
    unpack p (negate p raw) = (unpack p raw).negated := by
  let v := unpack p raw
  have ok : Valid p v := unpack_valid ..
  have valid : Valid p v.negated := ok
  calc
    _ = unpack p (negate p (encode p v)) := by rw [encode_unpack]
    _ = v.negated := by rw [negate_encode ok, unpack_encode valid]

def flip : Number → Number
  | .finite s n e => .finite (!s) n e
  | .infinity s => .infinity (!s)
  | .nan s q f => .nan (!s) q f

private theorem value_negated (p : Precision) (v : Fields) :
    value p v.negated = flip (value p v) := by
  unfold value
  dsimp only [Fields.negated]
  split <;> first | rfl | split <;> rfl

theorem decode_negate (p : Precision) (raw : Raw p) :
    decode p (negate p raw) = flip (decode p raw) := by
  rw [decode_eq, unpack_negate, value_negated, decode_eq]

theorem negate_twice (p : Precision) (a : Raw p) : negate p (negate p a) = a := by
  apply decode_inj
  simp only [decode_negate]
  cases decode p a <;> simp [flip]

def IsNaN (p : Precision) (bits : Raw p) : Prop :=
  let v := unpack p bits
  v.exponent = p.special ∧ v.fraction ≠ 0

def Quiet (p : Precision) (bits : Raw p) : Prop :=
  IsNaN p bits ∧ p.unit / 2 ≤ (unpack p bits).fraction

/-- Arithmetic admits an arbitrary quiet NaN representation at a
    NaN result. Every other result has one allowed bit pattern. -/
def Admits (p : Precision) (reference actual : Raw p) : Prop :=
  (IsNaN p reference ∧ Quiet p actual) ∨ (¬ IsNaN p reference ∧ reference = actual)

def quiet : Number → Bool
  | .nan _ q _ => q
  | _ => false

theorem nan_iff (p : Precision) (bits : Raw p) : (decode p bits).isNaN ↔ IsNaN p bits := by
  rw [decode_eq]
  have := (unpack_valid p bits).1
  unfold value IsNaN
  split <;> first | (simp [Number.isNaN]; omega) | split <;> simp [Number.isNaN] <;> omega

theorem quiet_iff (p : Precision) (bits : Raw p) : quiet (decode p bits) ↔ Quiet p bits := by
  rw [decode_eq]
  have := (unpack_valid p bits).1
  unfold value Quiet IsNaN
  split <;> first | (simp [quiet]; omega) | split <;> simp [quiet] <;> omega

/-- Characterize Core's actual arithmetic observation predicate.
    This includes the sign of zero and the sign of infinity. -/
theorem agrees_iff (p : Precision) (reference actual : Raw p) :
    agrees p reference actual ↔ Admits p reference actual := by
  rw [Admits, ← nan_iff, ← quiet_iff]
  unfold agrees
  cases decode p reference <;> cases decode p actual <;> simp [Number.isNaN, quiet]
  rename_i s q f s' q' f'
  cases q' <;> rfl

end ViveProofs.Arithmetic.Floating
