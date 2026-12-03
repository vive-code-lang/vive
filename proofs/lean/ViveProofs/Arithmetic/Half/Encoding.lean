-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Encoding

/-!
# VC-001 · Binary16 and bfloat16 word encodings

A sign bit, exponent and fraction occupy the 16 low bits of a
word. These formats have 10 or 7 fraction bits respectively.
`value` interprets a finite significand at its binary scale and
classifies signed infinities and quiet or signaling NaNs with
their fraction payload. The sign remains explicit for zero.

The field decoder and encoder are mutual inverses on valid
fields and on every raw encoding. The canonical quiet NaN has
positive sign and exactly the quiet bit set in its fraction.
-/

namespace ViveProofs.Arithmetic.Half

open Floating (Fields)
open Vive.IEEE (Number)

inductive Format where
  | binary16
  | bfloat16
  deriving Repr, DecidableEq

abbrev Raw := BitVec 16

def Format.fractionBits : Format → Nat
  | .binary16 => 10
  | .bfloat16 => 7

def Format.unit (p : Format) := 2^p.fractionBits
def Format.special (p : Format) := 2^(15 - p.fractionBits) - 1
def Format.bias (p : Format) := (p.special / 2 : Nat)

abbrev Valid (p : Format) (v : Fields) := v.exponent ≤ p.special ∧ v.fraction < p.unit

def encoding (p : Format) (v : Fields) :=
  (if v.negative then 2^15 else 0) + v.exponent * p.unit + v.fraction

def encode (p : Format) (v : Fields) : Raw := BitVec.ofNat 16 (encoding p v)

def unpack (p : Format) (x : Raw) : Fields :=
  ⟨decide (2^15 ≤ x.toNat), x.toNat / p.unit % (p.special + 1), x.toNat % p.unit⟩

def significand (p : Format) (v : Fields) := (if v.exponent = 0 then 0 else p.unit) + v.fraction

def scale (p : Format) (v : Fields) := (↑(max 1 v.exponent) : Int) - p.bias - p.fractionBits

def value (p : Format) (v : Fields) : Number :=
  if v.exponent < p.special then .finite v.negative (significand p v) (scale p v)
  else if v.fraction = 0 then .infinity v.negative
  else .nan v.negative (decide (p.unit / 2 ≤ v.fraction)) v.fraction

def decode (p : Format) (raw : Raw) := value p (unpack p raw)

def quietFields (p : Format) : Fields := ⟨false, p.special, p.unit/2⟩

def quiet (p : Format) : Raw := encode p (quietFields p)

abbrev nan (p : Format) (x : Raw) := (unpack p x).exponent = p.special ∧ (unpack p x).fraction ≠ 0

theorem unpack_valid (p : Format) (x : Raw) : Valid p (unpack p x) := by
  have h := Nat.mod_lt (x.toNat / p.unit) (Nat.zero_lt_succ p.special)
  exact ⟨Nat.le_of_lt_succ h, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem encoding_lt (valid : Valid p v) : encoding p v < 2^16 := by
  cases p <;> simp [Valid, encoding, Format.special, Format.unit, Format.fractionBits] at valid ⊢ <;> split <;> omega

theorem encoded_nat (valid : Valid p v) : (encode p v).toNat = encoding p v :=
  Nat.mod_eq_of_lt (encoding_lt valid)

theorem unpack_encode (valid : Valid p v) : unpack p (encode p v) = v := by
  simp only [unpack, encoded_nat valid]
  obtain ⟨s, e, f⟩ := v
  cases p <;> cases s <;> simp [Valid, encoding, Format.special, Format.unit, Format.fractionBits] at valid ⊢ <;> omega

theorem encode_unpack (p : Format) (x : Raw) : encode p (unpack p x) = x := by
  apply BitVec.eq_of_toNat_eq
  rw [encoded_nat (unpack_valid ..)]
  have h := x.isLt
  cases p <;> simp [unpack, encoding, Format.special, Format.unit, Format.fractionBits] <;> split <;> omega

theorem encoded_bits (p : Format) (x : Raw) : encoding p (unpack p x) = x.toNat := by
  rw [← encoded_nat (unpack_valid ..), encode_unpack]

theorem quiet_valid (p : Format) : Valid p (quietFields p) := by cases p <;> decide

theorem unpack_quiet (p : Format) : unpack p (quiet p) = quietFields p := unpack_encode (quiet_valid p)

theorem decode_quiet (p : Format) : decode p (quiet p) = .nan false true (p.unit / 2) := by
  rw [decode, unpack_quiet]
  cases p <;> rfl

theorem quiet_binary16 : (quiet .binary16).toNat = 0x7e00 := rfl
theorem quiet_bfloat16 : (quiet .bfloat16).toNat = 0x7fc0 := rfl

end ViveProofs.Arithmetic.Half
