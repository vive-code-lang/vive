-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Typed
import ViveProofs.Arithmetic.Conversion.Word
import ViveProofs.Arithmetic.Evaluation
import Vive.IEEE.Ambient.Integer
import ViveProofs.Arithmetic.Floating.Encoding

/-! Align the hidden bit of a finite IEEE magnitude at bit 63.
A shift then discards its fractional part. Large exponents and the
signed boundary have separate refusal cases. -/
namespace ViveProofs.Arithmetic.Floating.Truncation
open Vive.Core
open Vive.IEEE
open Vive.IEEE.Ambient (integral whole)

private theorem bias_bounds (p : Precision) : 2 ≤ p.bias ∧ p.bias.toNat + 63 < p.special := by
  cases p <;> decide

private theorem width_bound (p : Precision) : p.fractionBits ≤ 63 := by
  cases p <;> decide

private theorem quotient (m : Nat) (e : Int) (a : Nat) (ok : e ≤ a) :
    m * 2^a / 2^((a:Int) - e).toNat = whole m e := by
  have powers : a + (-e).toNat = e.toNat + ((a:Int)-e).toNat := by omega
  calc
    _ = (m * 2^a * 2^(-e).toNat) / (2^((a:Int)-e).toNat * 2^(-e).toNat) :=
      (Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)).symm
    _ = (m * 2^e.toNat * 2^((a:Int)-e).toNat) / (2^(-e).toNat * 2^((a:Int)-e).toNat) := by
      rw [Nat.mul_assoc, ←Nat.pow_add, powers, Nat.pow_add, ←Nat.mul_assoc, Nat.mul_comm (2^((a:Int)-e).toNat)]
    _ = _ := Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _)

private def aligned (p : Precision) (v : Fields) := (p.unit + v.fraction) * 2^(63-p.fractionBits)
private def distance (p : Precision) (v : Fields) := p.bias.toNat + 63 - v.exponent

private theorem magnitude (v : Fields) (good : Valid p v) (fit : v.exponent ≤ p.bias.toNat + 63) :
    (if distance p v < 64 then aligned p v / 2^(distance p v) else 0) =
      whole (significand p v) (scale p v) := by
  have bias := (bias_bounds p).1
  have shift : scale p v = ((max 1 v.exponent : Nat) : Int) - p.bias - p.fractionBits := rfl
  have frac := width_bound p
  have ok : scale p v ≤ ((63-p.fractionBits : Nat) : Int) := by rw [shift]; omega
  rw [←quotient _ _ (63-p.fractionBits) ok]
  split
  · rename_i normal
    have nz : v.exponent ≠ 0 := by unfold distance at normal; omega
    have dist : (((63-p.fractionBits : Nat) : Int) - scale p v).toNat = distance p v := by
      rw [shift]; unfold distance
      omega
    simp [aligned,significand,nz,dist]
  · rename_i tiny
    have shifts : 64 ≤ (((63-p.fractionBits : Nat) : Int) - scale p v).toNat := by
      unfold distance at tiny
      rw [shift]
      omega
    apply Eq.symm
    apply Nat.div_eq_of_lt
    have mag : significand p v < 2^(p.fractionBits+1) := by
      have small := good.2
      unfold significand Precision.unit at *
      rw [Nat.pow_succ]
      split <;> omega
    calc
      _ < 2^(p.fractionBits+1) * 2^(63-p.fractionBits) :=
        Nat.mul_lt_mul_of_pos_right mag (Nat.two_pow_pos _)
      _ = 2^64 := by rw [←Nat.pow_add]; congr 1; omega
      _ ≤ _ := Nat.pow_le_pow_right (by decide) shifts

private theorem too_big (p : Precision) (v : Fields) (high : p.bias.toNat + 63 < v.exponent) :
    2^64 ≤ whole (significand p v) (scale p v) := by
  have bias := (bias_bounds p).1
  have shift : scale p v = ((max 1 v.exponent : Nat) : Int) - p.bias - p.fractionBits := rfl
  have frac := width_bound p
  have pos : 0 < scale p v := by rw [shift]; omega
  have mag : 2^p.fractionBits ≤ significand p v := by
    simp [significand,Precision.unit,show v.exponent ≠ 0 by omega]
  unfold whole
  rw [show (-scale p v).toNat = 0 by omega, Nat.pow_zero,Nat.div_one]
  calc
    _ ≤ 2^(p.fractionBits + (scale p v).toNat) := Nat.pow_le_pow_right (by decide) (by rw [shift]; omega)
    _ = 2^p.fractionBits * 2^(scale p v).toNat := Nat.pow_add ..
    _ ≤ _ := Nat.mul_le_mul_right _ mag

private theorem interval (r : IntRep) : -(2^63) ≤ r.lower ∧ r.upper < 2^64 := by
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> decide

private theorem rejected (valid : Representable d) (outside : x < -(2^63) ∨ 2^64 ≤ x) : checked d x = none := by
  have lim := interval d.rep
  simp only [Representable] at valid
  unfold checked
  rw [if_neg (by omega)]

def sign (p : Precision) := (signWeight p).toUInt64
def unsigned (p : Precision) (raw : Raw p) := raw.toNat.toUInt64 &&& (sign p - 1)
def exponent (p : Precision) (raw : Raw p) := unsigned p raw >>> p.fractionBits.toUInt64
def valueBits (p : Precision) (raw : Raw p) :=
  unsigned p raw <<< (63-p.fractionBits).toUInt64 ||| (0x8000000000000000 : UInt64)

private theorem shifted (x : UInt64) : (x ||| (0x8000000000000000 : UInt64)).toNat = x.toNat % 2^63 + 2^63 := by
  have high : (0x8000000000000000 : UInt64).toNat = 2^63 := by decide
  have form := Conversion.Scaling.setBit (env:=fun _ => 0) (x:=.lit x) high
  change (x ||| (0x8000000000000000 : UInt64)).toNat = x.toNat % 2^63 + 2^63 * (2 * (x.toNat / 2^63 / 2) + 1) at form
  have lt := x.toNat_lt
  rw [form]; omega

private theorem masked (p : Precision) (raw : Raw p) :
    (unsigned p raw).toNat = raw.toNat % signWeight p := by
  have mask : (sign p - 1).toNat = 2 ^ (p.width-1)-1 := by cases p <;> decide
  have small : raw.toNat < 2^64 := by
    exact Nat.lt_of_lt_of_le raw.isLt (by cases p <;> decide)
  rw [unsigned,UInt64.toNat_and,mask,Nat.and_two_pow_sub_one_eq_mod,signWeight]
  simp [Nat.mod_eq_of_lt small]

private theorem exp_field (p : Precision) (raw : Raw p) :
    (exponent p raw).toNat = (unpack p raw).exponent := by
  rw [exponent,UInt64.toNat_shiftRight,masked,Nat.shiftRight_eq_div_pow]
  cases p <;>
    simp [unpack,signWeight,Precision.width,Precision.fractionBits,Precision.special,Precision.exponentBits,Precision.unit] <;> omega

private theorem aligned_field (p : Precision) (raw : Raw p) :
    (valueBits p raw).toNat = aligned p (unpack p raw) := by
  rw [valueBits,shifted,UInt64.toNat_shiftLeft,masked,Nat.shiftLeft_eq]
  cases p <;>
    simp [aligned,unpack,signWeight,Precision.width,Precision.fractionBits,Precision.exponentBits,Precision.unit] <;> omega

private theorem negative_field (p : Precision) (raw : Raw p) :
    (raw.toNat.toUInt64 < sign p) ↔ (unpack p raw).negative = false := by
  have hi : raw.toNat < 2^p.width := raw.isLt
  change raw.toNat.toUInt64.toNat < (sign p).toNat ↔ _
  cases p <;>
    simp [unpack,sign,signWeight,Precision.width,Precision.fractionBits,Precision.exponentBits] at hi ⊢ <;> omega

private abbrev s64 := IntRep.mk true .u64
private abbrev u64 := IntRep.mk false .u64

def positive (d : IntDomain) (n : UInt64) := (IntOp.mk .cast u64 d).eval n 0

def negative (d : IntDomain) (n : UInt64) :=
  if n ≤ 0x8000000000000000 then (IntOp.mk .cast s64 d).eval (0 - n) 0 else none

private theorem encoded_cast (valid : Representable d) (fit : InRange rep n) (zero : InRange rep 0) :
    (IntOp.mk .cast rep d).eval (intWord n) 0 = (checked d n).map intWord :=
  eval_eq (.mk .cast rep d) n 0 valid fit zero

private theorem positive_exact (valid : Representable d) (n : UInt64) :
    positive d n = (checked d n.toNat).map intWord := by
  unfold positive
  conv => lhs; arg 2; rw [←(count_word n).2]
  exact encoded_cast valid (count_word n).1 (by decide)

private theorem negated (n : UInt64) : 0 - n = intWord (-(n.toNat:Int)) := by
  apply UInt64.toNat_inj.mp
  rw [encode_nat,UInt64.toNat_sub]
  have small := n.toNat_lt
  simp
  omega

private theorem negative_exact (valid : Representable d) (n : UInt64) :
    negative d n = (checked d (-(n.toNat : Int))).map intWord := by
  unfold negative
  by_cases h : n.toNat ≤ 2^63
  · rw [if_pos (show n ≤ 0x8000000000000000 from h)]
    have fit : InRange s64 (-(n.toNat : Int)) := by
      change -(2^63) ≤ -(n.toNat:Int) ∧ -(n.toNat:Int) ≤ 2^63 - 1
      omega
    rw [negated]
    exact encoded_cast valid fit (by decide)
  rw [if_neg (show ¬n ≤ 0x8000000000000000 from h), rejected valid (by omega)]
  rfl

def limit (p : Precision) := (p.bias.toNat + 63).toUInt64

def convert (p : Precision) (raw : Raw p) (d : IntDomain) : Option UInt64 :=
  let exp := exponent p raw
  if limit p < exp then none else
  let shift := limit p - exp
  if shift < 64 then
    let n := valueBits p raw >>> shift
    if raw.toNat.toUInt64 < sign p then positive d n else negative d n
  else positive d 0

theorem conversion_exact (p : Precision) (raw : Raw p) (valid : Representable d) :
    convert p raw d = ((integral (decode p raw)).bind (checked d)).map intWord := by
  rw [decode_eq]
  let v := unpack p raw
  have maxexp : (limit p).toNat = p.bias.toNat + 63 := by cases p <;> rfl
  have large : limit p < exponent p raw ↔ p.bias.toNat + 63 < v.exponent := by
    change (limit p).toNat < (exponent p raw).toNat ↔ _
    rw [maxexp,exp_field]
  let shift := limit p - exponent p raw
  change convert p raw d = ((integral (value p v)).bind (checked d)).map intWord
  have bias := (bias_bounds p).2
  by_cases inf : ¬v.exponent < p.special
  · have high : limit p < exponent p raw := large.mpr (by omega)
    unfold convert value
    simp only [high,inf,↓reduceIte]
    split <;> rfl
  have finite : v.exponent < p.special := by omega
  simp only [value,if_pos finite,integral,Option.bind]
  by_cases high : p.bias.toNat + 63 < v.exponent
  · have wide := too_big p v high
    rw [convert,if_pos (large.mpr high),rejected valid (by split <;> omega)]
    rfl
  rw [←magnitude v (unpack_valid ..) (by omega)]
  have dist : shift.toNat = distance p v := by
    have lim := (limit p).toNat_lt
    unfold shift distance
    rw [UInt64.toNat_sub,maxexp,exp_field]
    change (2^64 - v.exponent + (p.bias.toNat + 63)) % 2^64 = _
    omega
  have normal : shift < 64 ↔ distance p v < 64 := by
    change shift.toNat < 64 ↔ _
    rw [dist]
  simp only [convert,large,high,↓reduceIte,show limit p - exponent p raw = shift from rfl,normal]
  by_cases fits : distance p v < 64
  · have amt : (valueBits p raw >>> shift).toNat = aligned p v / 2^(distance p v) := by
      rw [UInt64.toNat_shiftRight,aligned_field,dist,Nat.mod_eq_of_lt fits,Nat.shiftRight_eq_div_pow]
    have s : (raw.toNat.toUInt64 < sign p) ↔ v.negative = false := negative_field p raw
    cases neg : v.negative <;> simp [fits,neg,s,positive_exact valid,negative_exact valid,amt]
  cases v.negative <;> simp [fits,positive_exact valid]

end ViveProofs.Arithmetic.Floating.Truncation
