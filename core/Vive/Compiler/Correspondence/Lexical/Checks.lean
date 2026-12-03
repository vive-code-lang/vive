-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Facts

/-! The Boolean result of each guard is determined by the current path.
    Source guards are stated in terms of the mathematical operation,
    including when a machine operator wraps before checking overflow. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR

def Decision.both {a b : Inputs → Prop} (l : Option (Decision f a)) (r : Option (Decision f b)) :
    Option (Decision f (fun v => a v ∧ b v)) :=
  match l, r with
  | some ⟨false,h⟩, _ => some ⟨false,fun v hv => by simp [h v hv]⟩
  | _, some ⟨false,h⟩ => some ⟨false,fun v hv => by simp [h v hv]⟩
  | some ⟨true,h⟩, some ⟨true,p⟩ => some ⟨true,fun v hv => by simp [h v hv,p v hv]⟩
  | _, _ => none

def Decision.iff {a b : Inputs → Prop} (r : Decision f a) (eq : ∀ v, a v ↔ b v) : Decision f b :=
  ⟨r.val, fun v h => (eq v).symm.trans (r.property v h)⟩

def Term.bias (x : Term) := Term.binary .xor x (.lit SignedWord.sign)

@[simp] theorem Term.eval_bias : (Term.bias x).eval v = SignedWord.bias (x.eval v) := by
  simp [Term.bias,SignedWord.bias,Term.eval,Bin.eval]

def Domain.term (d : Domain) (x : Term) := if d.signed then x.bias else x

@[simp] theorem Domain.eval_term (d : Domain) (x : Term) : (d.term x).eval v = d.carrier (x.eval v) := by
  unfold term carrier; split <;> simp

def Domain.tests (d : Domain) (x : Term) : List Test :=
  if d = .word then [] else [⟨.atMost,.lit d.lo,d.term x⟩,⟨.atMost,d.term x,.lit d.hi⟩]

theorem Domain.tests_iff (d : Domain) (x : Term) :
    Tests.hold (d.tests x) v ↔ d.contains (x.eval v) := by
  by_cases h : d = .word
  · simp [h,tests,Tests.hold,Domain.contains_word]
  simp [Tests.hold,tests,h,Test.holds,Term.eval,WordRelation.holds,between,UInt64.le_iff_toNat_le]

def within? (f : Facts) (x : Term) (d : Domain) :
    Option (Decision f fun v => d.contains (x.eval v)) := do
  let w := d.term x
  if one : d.lo = d.hi then
    if let some ok := f.decide? ⟨.equal,w,.lit d.lo⟩ then
      return ok.iff fun _ => by
        simp only [w,Domain.between,Test.holds,Term.eval,WordRelation.holds,UInt64.le_iff_toNat_le,
          Domain.eval_term,one]
        omega
  let ok ← Decision.both (f.decide? ⟨.atMost,.lit d.lo,w⟩) (f.decide? ⟨.atMost,w,.lit d.hi⟩)
  return ok.iff fun _ => by simp [w,Domain.between,Test.holds,Term.eval,WordRelation.holds,UInt64.le_iff_toNat_le]

private def guard (k : Arithmetic) (x y : Term) : Test :=
  match k with
  | .add => ⟨.atMost, x, .binary .add x y⟩
  | .sub => ⟨.atMost, y, x⟩
  | .mul => ⟨.equal, .binary .mulHi x y, .lit 0⟩

private theorem guard_eq (k : Arithmetic) (x y : Term) :
    (guard k x y).holds v ↔ k.fits (x.eval v) (y.eval v) := by
  rw [←Arithmetic.guard_exact]
  cases k <;> simp [guard,Test.holds,WordRelation.holds,Term.eval,Arithmetic.passes,Cmp.eval,
    UInt64.le_iff_toNat_le,←UInt64.toNat_inj]

def fits? (f : Facts) (k : Arithmetic) (x y : Term) :
    Option (Decision f fun v => k.fits (x.eval v) (y.eval v)) := do
  if let some d := f.decide? (guard k x y) then
    return d.iff (fun _ => guard_eq k x y)
  if h : k = .add then
    let a := Limits.infer f x
    let b := Limits.infer f y
    if ok : a.hi + b.hi < 2^64 then
      return ⟨true,fun _ seen => by
        have := a.valid seen
        have := b.valid seen
        simp [h,Arithmetic.fits]
        omega⟩
  none

def validShift (left : Bool) (x y : UInt64) :=
  y.toNat < 64 ∧ (left = true → x.toNat * 2^y.toNat < 2^64)
instance : Decidable (validShift l x y) := by unfold validShift; infer_instance

private def countTest (y : Term) : Test := ⟨.atMost,y,.lit 63⟩
private def limitTest (x y : Term) : Test := ⟨.atMost,x,.binary .shr (.lit (UInt64.ofNat (2^64-1))) y⟩

private theorem count_ok (x y : Term) :
    (countTest y).holds v ↔ validShift false (x.eval v) (y.eval v) := by
  simp [countTest,Test.holds,WordRelation.holds,Term.eval,validShift]
  omega

private theorem left_ok (x y : Term) :
    (countTest y).holds v ∧ (limitTest x y).holds v ↔ validShift true (x.eval v) (y.eval v) := by
  simpa [countTest,limitTest,Test.holds,WordRelation.holds,Term.eval,validShift,Cmp.eval,
    UInt64.le_iff_toNat_le] using Arithmetic.shift_guard (x.eval v) (y.eval v)

def shift? (f : Facts) (left : Bool) (x y : Term) :
    Option (Decision f fun v => validShift left (x.eval v) (y.eval v)) :=
  match left with
  | false => (f.decide? (countTest y)).map fun d => d.iff fun _ => count_ok x y
  | true => (Decision.both (f.decide? (countTest y)) (f.decide? (limitTest x y))).map
      fun d => d.iff fun _ => left_ok x y

def zero? (f : Facts) (y : Term) : Option (Decision f fun v => y.eval v = 0) := do
  let d ← f.decide? ⟨.equal,y,.lit 0⟩
  return d.iff fun _ => by simp [Test.holds,WordRelation.holds,Term.eval,←UInt64.toNat_inj]

end Vive.Compiler.Correspondence.Lexical
