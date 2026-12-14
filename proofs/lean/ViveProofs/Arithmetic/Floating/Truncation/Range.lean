-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Truncation
import ViveProofs.Arithmetic.Ambient.Threshold
import ViveProofs.Arithmetic.Admission

/-! The admissible bit intervals of a finite floating argument. -/
namespace ViveProofs.Arithmetic.Floating.Truncation
open Vive.Core Vive.IEEE
open Vive.IEEE.Ambient (integral whole)
open ViveProofs.Arithmetic.Ambient (magnitude_cut cut_le_special)

open Vive.Core.Truncation (startLimit endLimit Range range)

def allowed (p : Precision) (d : IntDomain) (s : Bool) (m : Nat) : Prop :=
  p.integerCut (startLimit d s) ≤ m ∧ m < p.integerCut (endLimit d s)

theorem interval (r : IntRep) : -(2^63) ≤ r.lower ∧ r.upper < 2^64 := by
  obtain ⟨s,w⟩ := r
  cases s <;> cases w <;> decide

theorem ends (valid : Representable d) (s : Bool) : endLimit d s ≤ 2^64 := by
  have bounds := interval d.rep
  unfold endLimit Representable at *
  split <;> omega

theorem starts (valid : Representable d) (s : Bool) : startLimit d s ≤ 2^64 := by
  have bounds := interval d.rep
  unfold startLimit Representable at *
  split <;> omega

def portion (p : Precision) (v : Fields) := whole (significand p v) (scale p v)
def result (p : Precision) (v : Fields) : Int :=
  if v.negative then -(portion p v:Int) else portion p v

theorem allowed_iff (valid : Representable d) (well : Valid p v) :
    allowed p d v.negative (Arithmetic.Ambient.magnitude p v) ↔
    v.exponent < p.special ∧ d.lo ≤ result p v ∧ result p v ≤ d.hi := by
  have top := cut_le_special p (ends valid v.negative)
  have finite : Arithmetic.Ambient.magnitude p v < p.integerCut (endLimit d v.negative) →
      v.exponent < p.special := by
    unfold Arithmetic.Ambient.magnitude
    intro ht
    exact Nat.lt_of_mul_lt_mul_right (show v.exponent * p.unit < p.special * p.unit by omega)
  have low := magnitude_cut well (startLimit d v.negative)
  have high := magnitude_cut well (endLimit d v.negative)
  unfold allowed result portion
  unfold startLimit endLimit at *
  cases hs : v.negative <;> simp only [hs,Bool.false_eq_true,↓reduceIte] at * <;> omega

def accepts (p : Precision) (v : Fields) : Range → Prop
  | .span first stop => first ≤ encoding p v ∧ encoding p v < stop
  | .signed pos neg =>
    let mag := Arithmetic.Ambient.magnitude p v
    mag < p.integerCut 1 ∨ mag < (if v.negative then neg else pos)

private theorem end_lt_sign (valid : Representable d) (s : Bool) :
    p.integerCut (endLimit d s) < signWeight p :=
  Nat.lt_of_le_of_lt (cut_le_special p (ends valid s)) (by cases p <;> decide)

theorem accepted_iff (valid : Representable d) (well : Valid p v) :
    accepts p v (range p d) ↔ allowed p d v.negative (Arithmetic.Ambient.magnitude p v) := by
  have mag := Arithmetic.Ambient.magnitude_sign well
  have top := end_lt_sign (p:=p) valid false
  have raw : encoding p v = (if v.negative then signWeight p else 0) + Arithmetic.Ambient.magnitude p v :=
    Nat.add_assoc ..
  have nil : p.integerCut 0 = 0 := by simp [Precision.integerCut]
  unfold range
  split
  · rename_i pos
    have no : endLimit d true = 0 := by simp only [endLimit,↓reduceIte]; omega
    cases h : v.negative <;> simp only [accepts,raw,allowed,h,Bool.false_eq_true,↓reduceIte,no,nil] <;> omega
  split
  · rename_i neg
    change accepts p v (.span (signWeight p + p.integerCut (startLimit d true))
      (signWeight p + p.integerCut (endLimit d true))) ↔ _
    have no : endLimit d false = 0 := by simp only [endLimit,Bool.false_eq_true,↓reduceIte]; omega
    cases h : v.negative <;> simp only [accepts,raw,allowed,h,Bool.false_eq_true,↓reduceIte,no,nil] <;> omega
  have lo : startLimit d v.negative = 0 := by unfold startLimit; split <;> omega
  have hi : 1 ≤ endLimit d v.negative := by unfold endLimit; split <;> omega
  have tiny := magnitude_cut well 1
  have high := magnitude_cut well (endLimit d v.negative)
  simp only [allowed,lo,nil,Nat.zero_le,true_and,accepts]
  cases h : v.negative <;> simp only [h,Bool.false_eq_true,↓reduceIte] at * <;> omega

def rangeFits : Range → Prop
  | .span a b => a < 2^64 ∧ b < 2^64
  | .signed a b => a < 2^63 ∧ b < 2^63

theorem range_fits (valid : Representable d) : rangeFits (range p d) := by
  have lo (s : Bool) : p.integerCut (startLimit d s) < signWeight p :=
    Nat.lt_of_le_of_lt (Arithmetic.Ambient.cut_le_special p (starts valid s)) (by cases p <;> decide)
  have sz : 2 * signWeight p ≤ 2^64 := by cases p <;> decide
  have a := lo true
  have b := lo false
  have i := end_lt_sign (p:=p) valid true
  have j := end_lt_sign (p:=p) valid false
  unfold range
  split
  · simp only [rangeFits]; omega
  split
  · change signWeight p + p.integerCut (startLimit d true) < 2^64 ∧
      signWeight p + p.integerCut (endLimit d true) < 2^64
    omega
  · simp only [rangeFits]; omega

end ViveProofs.Arithmetic.Floating.Truncation
