-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType
import Vive.Surface.Intrinsic
import Vive.Surface.Syntax.Cursor

/-! A declaration can select either bound of a built-in integer.
    Body names enter scope after the declaration. -/
namespace Vive.Surface

def integerLimit? (d : Core.IntRep) (key : String) : Option Int :=
  (NumericMember.named? key).bind (·.bound? d.lower d.upper)

def Parser.declaredInteger : Parse Int := do
  let some bounds := Intrinsic.integer? (← peek).text | Parser.signedNumber
  let name ← take
  if ← accept "(" then
    let n ← Parser.signedNumber
    expect ")"
    unless (Core.IntDomain.full bounds).contains n do
      syntaxError name s!"'{n}' is outside {name.text}"
    return n
  expect "."
  let key ← take
  let some value := integerLimit? bounds key.text | syntaxError key "expected min or max"
  return value

def Parser.wholeInterval? (name next : Token) : Option Core.IntRep :=
  if next.text == "." || next.text == "(" then none else Intrinsic.integer? name.text

def Parser.intervalWords (name : Token) (lo hi : Int) : Parse (List String) :=
  match Core.IntType.bounded name.text lo hi with
  -- The nominal reader strips pub and normalizes spacing. Point to the declaration.
  | .error why => parseError {name with sourceColumn := 1} "S_TYPE" why
  | .ok _ => pure ["domain",name.text,"=",toString lo,"..=",toString hi]

/-- Normalize endpoints as exact integers before choosing their carrier. -/
def Parser.domainWords : Parse (List String) := do
  expect "domain"
  let name ← declaredName
  expect "="
  if let some rep := wholeInterval? (← peek) (← peekAt 1) then
    discard take
    return ["domain",name.text,"=",rep.spelling]
  let first ← declaredInteger
  let dots ← peek
  let last ← if dots.text == ".." || dots.text == "..=" then do
    discard take
    let hi ← declaredInteger
    pure (if dots.text == ".." then hi - 1 else hi)
    else pure first
  intervalWords name first last

end Vive.Surface
