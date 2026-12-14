-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Bounds
import Vive.Surface.Frame.Numeric

/-! Select the representation and operands of a condition before emitting
    its result or either of its continuations. -/
namespace Vive.Surface.Frame

def predicateSyntax : Expr → Bool
  | .unary op _ => op.text == "!"
  | .binary op .. => op.text == "&&" || op.text == "||" || (comparison? op.text).isSome
  | .call op _ => membership op.text
  | _ => false

/-- Locate a decimal zero after the comparison orders its operands.
    Its sign and exponent do not affect the numerical relation. -/
def zeroOnRight? (e : Expr) (swapped : Bool) : Option Bool := do
  let .binary _ a b := e | none
  let zero := fun atom => (decimalAtom? atom).any fun t =>
    let digits := t.text.toSubstring.takeWhile fun c => c != 'e' && c != 'E'
    !digits.any (fun c => c.isDigit && c != '0')
  if zero a then return swapped
  if zero b then return !swapped
  none

def booleanSyntax (e : Expr) := (e matches .boolean ..) || predicateSyntax e

def RecordShapes.choiceType (shapes : RecordShapes) (resolve : String → Option Core.Ty)
    (a b : Expr) (x y : String) : String :=
  if x == y then x else
  match shapes.scalar? x, shapes.scalar? y with
  | none, none => x
  | sx, sy =>
    let x := shapes.resolvedNumberType resolve x sx
    let y := shapes.resolvedNumberType resolve y sy
    if x == "bool" && y == "bool" then "bool"
    else (shapes.selectionType? a b x y).getD "word"

inductive PredicateForm where
  | bits | literals

/-- Only unrestricted integer representations admit int.bits.
    A range can receive both outcomes as literals if both fit. -/
def PredicateForm.ofScalar? (scalar : Core.Ty) : Option PredicateForm := do
  if scalar matches .boolean then return .literals
  guard (!(scalar matches .word))
  let d ← scalar.intDomain?
  if d.unrestricted && !(scalar matches .integer (.interval ..)) then return .bits
  guard (d.contains 0 && d.contains 1)
  return .literals

def RecordShapes.predicateForm? (shapes : RecordShapes) (ty : String) : Option PredicateForm :=
  (shapes.scalar? ty).bind PredicateForm.ofScalar?

/-- Short circuits and negated comparison chains use both continuations. -/
def compoundGuard : Expr → Bool
  | .unary {text := "!", ..} (.call op _) => membership op.text && op.text != "in bytes"
  | .unary op e => op.text == "!" && compoundGuard e
  | .binary op .. => op.text == "&&" || op.text == "||"
  | _ => false

end Vive.Surface.Frame
