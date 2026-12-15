-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Bounds
import Vive.Surface.Frame.Numeric

/-! Select the representation and operands of a condition before emitting
    its result or either of its continuations. -/
namespace Vive.Surface.Frame

def shortCircuitOp (op : String) := op == "&&" || op == "||"

def predicateSyntax : Expr → Bool
  | .unary op _ => op.text == "!"
  | .binary op .. => shortCircuitOp op.text || (comparison? op.text).isSome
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

/-- Two predicates can select 0 or 1 directly for a word XOR.
    When inferring the representation, inspect a scalar leaf first. -/
def RecordShapes.booleanXor {m} [Monad m] (shapes : RecordShapes) (dst : Option String)
    (expr : α → Expr) (ty : α → m String) (x y : α) (numericPeer : Option α := none) : m Bool := do
  if dst.any shapes.boolean then return true
  if predicateSyntax (expr x) && predicateSyntax (expr y) && dst.any shapes.isWord then return false
  let (a,b) := if expr x matches .name .. | .literal .. then (x,y) else (y,x)
  if !shapes.boolean (← ty a) then return false
  -- A numeric XOR with a Boolean right operand has a numeric left operand.
  if let some other := numericPeer then
    if shapes.boolean (← ty other) then return false
  return shapes.boolean (← ty b)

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
  | .binary op .. => shortCircuitOp op.text
  | _ => false

end Vive.Surface.Frame
