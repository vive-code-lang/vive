-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Intrinsic
import Vive.Surface.Syntax.Cursor

/-! A declaration can select either bound of a built-in integer.
    Body names enter scope after the declaration. -/
namespace Vive.Surface

def integerLimit? (d : Core.IntRep) (key : String) : Option Int :=
  (NumericMember.named? key).bind (·.bound? d.lower d.upper)

def Parser.declaredInteger : Parse Int := do
  let some bounds := Intrinsic.integer? (← peek).text | Parser.signedNumber
  discard take
  expect "."
  let key ← take
  let some value := integerLimit? bounds key.text | syntaxError key "expected min or max"
  return value

end Vive.Surface
