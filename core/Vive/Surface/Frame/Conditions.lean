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

def booleanSyntax (e : Expr) := (e matches .boolean ..) || predicateSyntax e

def RecordShapes.choiceType (shapes : RecordShapes) (a b : Expr) (x y : String) : String :=
  if shapes.boolean x && shapes.boolean y then "bool"
  else (shapes.selectionType? true a b x y).getD "word"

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

/-- A tested receiver evaluates its live inputs as a logical call.
    Only the trailing vacant places participate in destination binding. -/
def Callable.testedInputs (c : Callable) (xs : Array Expr) : Except String (Array Expr × List (String × String)) := do
  let vacant := c.frame.formals.filterMap fun f => if f.live then none else some f.name
  if vacant.isEmpty then return (xs,[])
  let scope? := xs.find? fun a => operandRange? a matches some .scope
  let mut args := xs
  let mut places := []
  for _ in vacant do
    let some e := args.back? | throw "supply a name for each vacant method argument"
    if operandRange? e matches some .scope then break
    -- Leave live overrides with the range for the logical input binder.
    if scope?.isSome && (namedArgument? e).any (fun pair => !vacant.contains pair.1.text) then break
    args := args.pop
    places := e :: places
  let bound ← if let some scope := scope? then do
      let (labels,tail) := places.span fun e => (namedArgument? e).isSome
      let gap := vacant.take (vacant.length - tail.length)
      if gap.contains anonymousResult then throw "supply the anonymous result positionally"
      let inferred ← namedSuffix "method place" gap id labels namedArgument?
        (fun name => some (.name (scope.site.token name)))
      pure (inferred ++ tail)
    else if places.any (fun e => (namedArgument? e).isSome) then
      namedSuffix "method place" vacant id places namedArgument? (fun _ => none)
    else pure places
  let outputs ← (vacant.zip bound).mapM fun (key,e) => do
    let .name n := e | throw "supply a name for each vacant method argument"
    return (key,n.text)
  return (args,outputs)

def testedMethod? (cursor : Cursor) : Option (Token × Array Expr × Cursor) := do
  let sel ← cursor.tokens[cursor.pos+1]?
  guard (sel.text == "." || sel.text == "[")
  let root := cursor.tokens[cursor.pos]!.text
  guard (cursor.hasPlace root || cursor.fieldNames.contains root)
  let .ok (.call t args) next := valueExpression 1 cursor | none
  guard (t.text.contains '.')
  return (t,args,next)

end Vive.Surface.Frame
