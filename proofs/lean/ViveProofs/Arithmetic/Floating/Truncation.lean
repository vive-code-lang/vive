-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Arithmetic.Floating.Truncation.Words
import ViveProofs.Arithmetic.Floating.Truncation.Range
import Vive.Core.Reference.Primitive.Execution
import ViveProofs.Arithmetic.Typed
import ViveProofs.Arithmetic.Conversion.Word
import ViveProofs.Arithmetic.Evaluation
import Vive.IEEE.Ambient.Integer
import ViveProofs.Arithmetic.Floating.Encoding

/-! The guard checks the destination interval on raw IEEE bits. For
admitted magnitudes of at least one, align the hidden bit at bit 63
and shift right to discard the fractional part. -/
namespace ViveProofs.Arithmetic.Floating.Truncation
open Vive.Core
open Vive.Core.Truncation (Words range cutoff)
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

private theorem negated (n : UInt64) : 0 - n = intWord (-(n.toNat:Int)) := by
  apply UInt64.toNat_inj.mp
  rw [encode_nat,UInt64.toNat_sub]
  have small := n.toNat_lt
  simp
  omega

def limit (p : Precision) := (p.bias.toNat + 63).toUInt64

private theorem wire (raw : Raw p) : raw.toNat.toUInt64.toNat = encoding p (unpack p raw) := by
  rw [←encoded_nat (unpack_valid p raw),encode_unpack]
  have lt : raw.toNat < 2^64 := Nat.lt_of_lt_of_le raw.isLt (by cases p <;> decide)
  simp [Nat.mod_eq_of_lt lt]

theorem mag_eq (raw : Raw p) : words.mag p raw.toNat.toUInt64 = unsigned p raw := by
  change raw.toNat.toUInt64 &&& (signWeight p - 1).toUInt64 = _
  rw [unsigned,show (signWeight p - 1).toUInt64 = sign p - 1 by cases p <;> decide]

private theorem magnitude_word (raw : Raw p) :
    (words.mag p raw.toNat.toUInt64).toNat = Arithmetic.Ambient.magnitude p (unpack p raw) := by
  rw [mag_eq,masked]
  cases p <;> simp [Arithmetic.Ambient.magnitude,unpack,signWeight,Precision.width,Precision.special,
    Precision.exponentBits,Precision.unit,Precision.fractionBits] <;> omega

private theorem key_lt (raw : Raw p) (fit : n < 2^63) :
    words.key p raw.toNat.toUInt64 < cutoff p n peer ↔ Arithmetic.Ambient.magnitude p (unpack p raw) < n := by
  rw [← magnitude_word]
  cases p with
  | binary32 =>
    change words.mag .binary32 raw.toNat.toUInt64 < n.toUInt64 ↔ _
    simp [UInt64.lt_iff_toNat_lt,Nat.mod_eq_of_lt (show n < 2^64 by omega)]
  | binary64 =>
    change (raw.toNat.toUInt64 <<< 1) < cutoff .binary64 n peer ↔ _
    rw [mag_eq,masked,UInt64.lt_iff_toNat_lt,UInt64.toNat_shiftLeft,Nat.shiftLeft_eq]
    simp only [cutoff,beq_iff_eq]
    split <;> simp [show signWeight .binary64 = 2^63 from rfl] <;> omega

private theorem tiny (raw : Raw p) :
    words.key p raw.toNat.toUInt64 < words.one p ↔ Arithmetic.Ambient.magnitude p (unpack p raw) < p.integerCut 1 := by
  have one : Nat.log2 1 = 0 := Nat.log2_two_pow (n:=0)
  have eq : p.integerLimit 0 = p.integerCut 1 := by
    simp [Precision.integerCut,Precision.integerStep,one]
  rw [←eq]
  exact key_lt raw (n := p.integerLimit 0) (peer := p.integerLimit 0) (by cases p <;> decide)

theorem read_guard (raw : Raw p) (fits : rangeFits r) :
    words.refuses p raw.toNat.toUInt64 r = false ↔ accepts p (unpack p raw) r := by
  have field := negative_field p raw
  cases r with
  | span first stop =>
    change first < 2^64 ∧ stop < 2^64 at fits
    change (decide (raw.toNat.toUInt64 < first.toUInt64) || decide (stop.toUInt64 ≤ raw.toNat.toUInt64)) = false ↔ _
    simp only [accepts, Bool.or_eq_false_iff,decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le,wire]
    simp [Nat.mod_eq_of_lt fits.1,Nat.mod_eq_of_lt fits.2]
  | signed pos neg =>
    change pos < 2^63 ∧ neg < 2^63 at fits
    let key := words.key p raw.toNat.toUInt64
    change (!decide (key < words.one p) && decide
      ((if decide (raw.toNat.toUInt64 < sign p) then cutoff p pos neg else cutoff p neg pos) ≤ key)) = false ↔ _
    simp only [accepts,Bool.and_eq_false_iff,decide_eq_false_iff_not,decide_eq_true_eq,field,UInt64.not_le]
    cases s : (unpack p raw).negative <;>
      simp [key,s,tiny raw,key_lt raw fits.1,key_lt raw fits.2]

private theorem shr (x y : UInt64) : x >>> (y%64) = x >>> y := by
  apply UInt64.toNat_inj.mp
  simp

private theorem shl (x y : UInt64) : x <<< (y%64) = x <<< y := by
  apply UInt64.toNat_inj.mp
  simp

private theorem sign_bit (raw : Raw p) :
    raw.toNat.toUInt64 >>> (p.width-1).toUInt64 = if (unpack p raw).negative then 1 else 0 := by
  apply UInt64.toNat_inj.mp
  have hi : raw.toNat < 2^p.width := raw.isLt
  cases p <;>
    simp [UInt64.toNat_shiftRight,Nat.shiftRight_eq_div_pow,unpack,signWeight,Precision.width,
      Precision.fractionBits,Precision.exponentBits] at hi ⊢ <;> split <;> simp <;> omega

private theorem signed_value (raw : Raw p) (n : UInt64) :
    words.signed p raw.toNat.toUInt64 n = if (unpack p raw).negative then 0 - n else n := by
  simp only [Words.signed,words,id,IR.Bin.eval,shr,sign_bit]
  split
  · rw [show (0:UInt64)-1 = -1 from rfl,UInt64.xor_neg_one,UInt64.sub_neg,← UInt64.neg_eq_not_add]
    rfl
  · simp

private theorem absolute_value (raw : Raw p) (high : (unpack p raw).exponent ≤ p.bias.toNat + 63)
    (nz : portion p (unpack p raw) ≠ 0) :
    (words.absolute p (words.mag p raw.toNat.toUInt64)).toNat = portion p (unpack p raw) := by
  let v := unpack p raw
  let shift := limit p - exponent p raw
  have abs : words.absolute p (words.mag p raw.toNat.toUInt64) = valueBits p raw >>> shift := by
    rw [mag_eq]
    simp only [Words.absolute,words,id,IR.Bin.eval,shr,shl,shift,limit,exponent,valueBits]
  have maxexp : (limit p).toNat = p.bias.toNat + 63 := by cases p <;> rfl
  have dist : shift.toNat = distance p v := by
    have lim := (limit p).toNat_lt
    unfold shift distance
    rw [UInt64.toNat_sub,maxexp,exp_field]
    change (2^64 - v.exponent + (p.bias.toNat + 63)) % 2^64 = _
    change v.exponent ≤ _ at high
    omega
  have amt := magnitude v (unpack_valid ..) high
  change _ = portion p v at amt
  have fits : distance p v < 64 := by
    apply Classical.byContradiction
    intro no
    rw [if_neg no] at amt
    exact nz amt.symm
  rw [if_pos fits] at amt
  rw [abs,UInt64.toNat_shiftRight,aligned_field,dist,Nat.mod_eq_of_lt fits,Nat.shiftRight_eq_div_pow]
  exact amt

theorem value_exact (valid : Representable d) (raw : Raw p)
    (ok : d.lo ≤ result p (unpack p raw) ∧ result p (unpack p raw) ≤ d.hi) :
    words.value p raw.toNat.toUInt64 d = intWord (result p (unpack p raw)) := by
  let v := unpack p raw
  let x := raw.toNat.toUInt64
  let m := words.mag p x
  let n := words.absolute p m
  have small : words.key p x < words.one p ↔ portion p v = 0 := by
    simp only [x,tiny,Arithmetic.Ambient.magnitude_cut (unpack_valid ..)]
    exact Nat.lt_one_iff
  let full := if 0 ≤ d.lo then n else if d.hi ≤ 0 then 0 - n else words.signed p x n
  have shape : words.value p x d =
      (if d.lo ≤ 0 ∧ 0 ≤ d.hi then (if decide (words.key p x < words.one p) then 0 else full) else full) := by
    change (if d.lo ≤ 0 ∧ 0 ≤ d.hi then (if words.below p x (range p d) then 0 else full) else full) = _
    split
    · simp only [range,if_neg (by omega : ¬0 < d.lo),if_neg (by omega : ¬d.hi < 0)]
      rfl
    · rfl
  rw [shape]
  change _ = intWord (result p v)
  change d.lo ≤ result p v ∧ result p v ≤ d.hi at ok
  by_cases zero : portion p v = 0
  · have z : result p v = 0 := by simp [result,zero]
    rw [z] at ok ⊢
    simp only [if_pos ok,decide_eq_true_eq,if_pos (small.mpr zero)]
    rfl
  simp only [decide_eq_true_eq,if_neg (mt small.mp zero),ite_self]
  have high : v.exponent ≤ p.bias.toNat + 63 := by
    apply Classical.byContradiction
    intro h
    have wide := too_big p v (by omega)
    change 2^64 ≤ portion p v at wide
    have bound := interval d.rep
    unfold Representable at valid
    unfold result at ok
    split at ok <;> omega
  have size : n.toNat = portion p v := absolute_value raw high zero
  have restored : words.signed p x n = if v.negative then 0 - n else n := signed_value raw n
  unfold full
  rw [restored]
  unfold result at ok ⊢
  by_cases neg : v.negative
  · rw [if_pos neg] at ok ⊢
    rw [if_neg (by omega : ¬0 ≤ d.lo)]
    simp only [if_pos neg,ite_self,negated,size]
  · rw [if_neg neg] at ok ⊢
    rw [if_neg (by omega : ¬d.hi ≤ 0)]
    simp only [if_neg neg,ite_self,←size,(count_word n).2]

/-- Check the integer interval on raw IEEE encodings before forming
    the magnitude. The instruction does not consult the host rounding
    mode or operate on a native floating value. -/
theorem formula_exact (valid : Representable d) (raw : Raw p) :
    (if words.refuses p raw.toNat.toUInt64 (range p d) then none else some (words.value p raw.toNat.toUInt64 d)) =
      ((Vive.IEEE.Ambient.integral (decode p raw)).bind (checked d)).map intWord := by
  let v := unpack p raw
  let z := result p v
  have well := unpack_valid p raw
  have admissible := (read_guard raw (range_fits (p:=p) valid)).trans ((accepted_iff valid well).trans (allowed_iff valid well))
  change (_ = false ↔ v.exponent < p.special ∧ d.lo ≤ z ∧ z ≤ d.hi) at admissible
  rw [decode_eq]
  change _ = ((Vive.IEEE.Ambient.integral (value p v)).bind (checked d)).map intWord
  by_cases finite : v.exponent < p.special
  · have val : Vive.IEEE.Ambient.integral (value p v) = some z := by
      rw [value,if_pos finite]
      rfl
    rw [val]
    by_cases ok : d.lo ≤ z ∧ z ≤ d.hi
    · have returns := admissible.mpr ⟨finite,ok⟩
      simp only [returns,Bool.false_eq_true,↓reduceIte,Option.bind,checked,if_pos ok,Option.map_some]
      exact congrArg some (value_exact valid raw ok)
    · have fails : words.refuses p raw.toNat.toUInt64 (range p d) = true := by
        apply Classical.byContradiction
        intro no
        exact ok (admissible.mp (Bool.eq_false_iff.mpr no)).2
      simp [fails,checked,ok]
  · have fails : words.refuses p raw.toNat.toUInt64 (range p d) = true := by
      apply Classical.byContradiction
      intro no
      exact finite (admissible.mp (Bool.eq_false_iff.mpr no)).1
    simp only [fails,↓reduceIte,value,if_neg finite]
    split <;> rfl

theorem reference (p : Precision) (d : IntDomain) (raw : Raw p) :
    Reference.truncate? p d raw = ((integral (decode p raw)).bind (checked d)).map intWord := by
  unfold Reference.truncate?
  cases integral (decode p raw) with
  | none => rfl
  | some n =>
    by_cases ok : d.lo ≤ n ∧ n ≤ d.hi <;> simp [checked,ok,IntDomain.contains,guard]

end ViveProofs.Arithmetic.Floating.Truncation
