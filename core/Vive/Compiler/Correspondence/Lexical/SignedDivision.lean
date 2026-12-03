-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.Operators
import Vive.Compiler.Correspondence.SignedWord.Division

/-! Match signed division and remainder to the candidate's unsigned
    divmod, sign restoration and quotient bound. The source operands
    are mathematical integers and the quotient truncates toward zero. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR
open SignedWord (integer fits)

def Term.extension (x : Term) := Term.binary (.ashr .u64) x (.lit 63)

@[simp] theorem Term.eval_extension (x : Term) : x.extension.eval v = SignedWord.extension (x.eval v) := by
  simp [Term.extension,SignedWord.extension,Term.eval]

namespace SignedDivision

private def orient (x mask : Term) := Term.binary .sub (.binary .xor x mask) mask

@[simp] private theorem eval_orient : (orient x mask).eval v = SignedWord.orient (x.eval v) (mask.eval v) := by
  simp [orient,Bin.eval,SignedWord.orient]

private def magnitude (x : Term) := orient x x.extension

@[simp] private theorem eval_magnitude : (magnitude x).eval v = SignedWord.magnitude (x.eval v) := by
  simp [magnitude,SignedWord.magnitude]

private def sign (x y : Term) := Term.binary .xor x.extension y.extension

@[simp] private theorem eval_sign : (sign x y).eval v = SignedWord.signOfQuotient (x.eval v) (y.eval v) := by
  simp [sign,Bin.eval,SignedWord.signOfQuotient]

private def absolute (rem : Bool) (x y : Term) := Term.divide rem (magnitude x) (magnitude y)

@[simp] private theorem abs_quot : (absolute false x y).eval v = SignedWord.absQuotient (x.eval v) (y.eval v) := by
  simp [absolute,div,SignedWord.absQuotient]

@[simp] private theorem abs_rem : (absolute true x y).eval v = SignedWord.absRemainder (x.eval v) (y.eval v) := by
  simp [absolute,div,SignedWord.absRemainder]

private def bound (x y : Term) := Term.binary .bor (sign x y) (.lit (SignedWord.sign-1))

@[simp] private theorem eval_bound : (bound x y).eval v = SignedWord.quotientBound (x.eval v) (y.eval v) := by
  simp [bound,SignedWord.quotientBound,Bin.eval,Term.eval]

private def nonzero? (f : Facts) (y : Term) : Option (Decision f fun v => integer (y.eval v) ≠ 0) := do
  let d ← f.decide? ⟨.different,magnitude y,.lit 0⟩
  return d.iff fun _ => by
    simp [Test.holds,Term.eval,WordRelation.holds,SignedWord.magnitude_value]

private def fit? (f : Facts) (x y : Term) :
    Option (Decision f fun v => fits ((integer (x.eval v)).tdiv (integer (y.eval v)))) := do
  let d ← f.decide? ⟨.atMost,absolute false x y,bound x y⟩
  return d.iff fun _ => by
    simp only [Test.holds,WordRelation.holds,abs_quot,eval_bound,←UInt64.le_iff_toNat_le,SignedWord.quotient_fits]

def quotient? (f : Facts) (x y : Term) :
    Option (Symbolic f fun v => SignedWord.calculate "/" (x.eval v) (y.eval v)) :=
  guarded (Decision.both (nonzero? f y) (fit? f x y)) (orient (absolute false x y) (sign x y)) (fun v => by
    by_cases h : integer (y.eval v) = 0 <;>
      simp [SignedWord.calculate,h,SignedWord.checked,SignedWord.quotient_value])

def remainder? (f : Facts) (x y : Term) :
    Option (Symbolic f fun v => SignedWord.calculate "%" (x.eval v) (y.eval v)) :=
  guarded (nonzero? f y) (orient (absolute true x y) x.extension) (fun v => by
    by_cases h : integer (y.eval v) = 0 <;>
      simp [SignedWord.calculate,h,SignedWord.checked,SignedWord.remainder_value,SignedWord.remainder_fits])

end SignedDivision

end Vive.Compiler.Correspondence.Lexical
