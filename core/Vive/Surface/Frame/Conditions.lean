-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Bounds
import Vive.Surface.Frame.Callable
import Vive.Surface.Frame.Numeric
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.Range

/-! Select the representation and operands of a condition before emitting
    its result or either of its continuations. -/
namespace Vive.Surface.Frame

def predicateSyntax : Expr → Bool
  | .unary op _ => op.text == "!"
  | .binary op .. => op.text == "&&" || op.text == "||" || (comparison? op.text).isSome
  | .call op _ => membership op.text
  | _ => false

inductive PredicateForm where
  | bits | literals

/-- Only unrestricted integer representations admit int.bits.
    A range can receive both outcomes as literals if both fit. -/
def RecordShapes.predicateForm? (shapes : RecordShapes) (ty : String) : Option PredicateForm := do
  if shapes.boolean ty then return .literals
  guard (shapes.fixedInteger ty)
  let d ← shapes.integerDomain? ty
  if d.unrestricted then return .bits
  guard (d.contains 0 && d.contains 1)
  return .literals

private def contextualInteger : Expr → Bool
  | .literal .. | .boolean .. => true
  | .unary _ x => contextualInteger x
  | .binary _ x y => contextualInteger x && contextualInteger y
  | _ => false

/-- Literals have no source domain and predicates already choose their
    representation from the receiving field. Other integer fields of a
    checked constructor receive a converted value after evaluation. -/
def RecordShapes.checkedPayload (shapes : RecordShapes) (ty : String) (e : Expr) : Bool :=
  shapes.isInteger ty && !contextualInteger e &&
  !(predicateSyntax e && (shapes.predicateForm? ty).isSome)

/-- Use a guard's named continuation as the short-circuit destination. -/
def compoundGuard : Expr → Bool
  | .unary op e => op.text == "!" && compoundGuard e
  | .binary op .. => op.text == "&&" || op.text == "||"
  | _ => false

end Vive.Surface.Frame
