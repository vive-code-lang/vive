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

/-- Normalize endpoints as exact integers before choosing their carrier. -/
def Parser.domainWords : Parse (List String) := do
  expect "domain"
  let name ← identifier
  expect "="
  if (← peekAt 1).text != "." then
    if let some rep := Intrinsic.integer? (← peek).text then
      discard take
      return ["domain",name.text,"=",rep.spelling]
  let first ← declaredInteger
  let dots ← peek
  let last ← if dots.text == ".." || dots.text == "..=" then do
    discard take
    let hi ← declaredInteger
    pure (if dots.text == ".." then hi - 1 else hi)
    else pure first
  return ["domain",name.text,"=",toString first,"..=",toString last]

end Vive.Surface
