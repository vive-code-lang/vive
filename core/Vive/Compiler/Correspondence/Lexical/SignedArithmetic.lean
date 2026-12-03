-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Lexical.SignedDivision
import Vive.Compiler.Correspondence.SignedWord.Multiplication

/-! Recognize sign-bit overflow tests for signed sums, differences
    and products. The accepted low word encodes the exact integer. -/
namespace Vive.Compiler.Correspondence.Lexical
open Core.IR
open SignedWord (integer fits)

namespace SignedArithmetic

private def high (x y : Term) :=
  let u := Term.binary .mulHi x y
  let a := Term.binary .band x.extension y
  let b := Term.binary .band y.extension x
  Term.binary .sub (.binary .sub u a) b

private theorem eval_high (x y : Term) :
    (high x y).eval v = SignedWord.highProduct (x.eval v) (y.eval v) := by
  simp [high,SignedWord.highProduct,Bin.eval]

def result (k : Arithmetic) (x y : Int) :=
  match k with | .add => x+y | .sub => x-y | .mul => x*y

private def test (k : Arithmetic) (x y : Term) : Test :=
  let r := Term.binary k.op x y
  match k with
  | .add => ⟨.less,.binary .band (.binary .xor x r) (.binary .xor y r),.lit SignedWord.sign⟩
  | .sub => ⟨.less,.binary .band (.binary .xor x y) (.binary .xor x r),.lit SignedWord.sign⟩
  | .mul => ⟨.equal,high x y,r.extension⟩

private theorem test_iff (k : Arithmetic) (x y : Term) :
    (test k x y).holds v ↔ fits (result k (integer (x.eval v)) (integer (y.eval v))) := by
  cases k <;> simp only [test,Test.holds,Term.eval_binary,Term.eval,WordRelation.holds,Arithmetic.op,Bin.eval,
    result,eval_high,Term.eval_extension,UInt64.toNat_inj]
  · exact SignedWord.add_fits _ _
  · exact SignedWord.sub_fits _ _
  · exact SignedWord.mul_fits _ _

private def valid? (f : Facts) (k : Arithmetic) (x y : Term) :
    Option (Decision f fun v => fits (result k (integer (x.eval v)) (integer (y.eval v)))) := do
  if let some d := f.decide? (test k x y) then
    return d.iff (fun _ => test_iff k x y)
  if sub : k = .sub ∧ x = .lit 0 then
    let d ← f.decide? ⟨.different,y,.lit SignedWord.sign⟩
    return d.iff (fun _ => by simp only [sub.1,sub.2,result,Test.holds,Term.eval,WordRelation.holds,ne_eq,
      UInt64.toNat_inj,SignedWord.negate_fits])
  none

private theorem encoded (k : Arithmetic) (x y : UInt64) :
    SignedWord.encode (result k (integer x) (integer y)) = k.op.eval x y := by
  cases k <;> simp [result,Arithmetic.op,Bin.eval,SignedWord.encode_add,SignedWord.encode_sub,SignedWord.mul_encode]

def check? (f : Facts) (k : Arithmetic) (x y : Term) :
    Option (Symbolic f fun v => SignedWord.checked (result k (integer (x.eval v)) (integer (y.eval v)))) :=
  guarded (valid? f k x y) (.binary k.op x y) (fun _ => by simp [SignedWord.checked,encoded])

end SignedArithmetic

end Vive.Compiler.Correspondence.Lexical
