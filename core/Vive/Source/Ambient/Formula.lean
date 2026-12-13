-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Result
import Vive.IEEE.Formula
import Vive.Surface.Syntax
import Vive.Surface.Lexer
import Vive.IEEE.Decimal
import Vive.Source.Float

/-! Parse positional floating formulas and convert supported
    expressions to the IEEE expression language. -/
namespace Vive.Source.Ambient

open Vive.Core

def inputIndex (name : String) : Result Nat := do
  let some n := (name.drop 1).toNat? | throw "expected a positional input such as x0"
  unless name == "x" ++ toString n do throw "expected a positional input such as x0"
  return n

inductive Builtin where
  | convert (kind : IEEE.InputKind)
  | exponent (fn : Fin IEEE.exponentMath.size)
  | integer (fn : Fin IEEE.integerMath.size)
  | unary (fn : Fin IEEE.unaryMath.size)
  | binary (fn : Fin IEEE.binaryMath.size)
  | select | bits | unknown

def builtin (n : String) : Builtin :=
  if let some k := IEEE.InputKind.conversion? n then .convert k
  else if let some fn := IEEE.mathIndex? IEEE.exponentMath n then .exponent fn
  else if let some fn := IEEE.mathIndex? IEEE.integerMath n then .integer fn
  else if let some fn := IEEE.mathIndex? IEEE.unaryMath n then .unary fn
  else if let some fn := IEEE.mathIndex? IEEE.binaryMath n then .binary fn
  else if n == "select" then .select
  else if n == "bits" then .bits else .unknown

def Builtin.problem (n : String) : Builtin → String
  | .convert _ => s!"expected {n}(positional input)"
  | .exponent _ => s!"expected {n}(value, signed-i32 input)"
  | .integer _ | .unary _ => s!"expected {n}(value)"
  | .binary _ => s!"expected {n}(left, right)"
  | .select => "expected select(condition, yes, no)"
  | .bits | .unknown => "expected bits(integer) for a floating constant"

def choose (condition yes no : IEEE.Expression) :=
  match condition with
  | .compare op l r => IEEE.Expression.select op l r yes no
  | _ => .conditional condition yes no

def bitConstant (p : IEEE.Precision) (n : Nat) : Result IEEE.Expression := do
  unless n < 2^p.width do throw s!"floating constant exceeds {p.spelling} representation"
  return .bits n.toUInt64

def binary? (word : String) : Option (IEEE.Expression → IEEE.Expression → IEEE.Expression) :=
  if let some op := IEEE.Comparison.ofSymbol? word then some (IEEE.Expression.compare op)
  else if let some op := IEEE.Binary.ofSymbol? word then some (IEEE.Expression.binary op)
  else match word with
  | "&&" => some (IEEE.Expression.logical .conjunction)
  | "||" => some (IEEE.Expression.logical .disjunction)
  | _ => none

def ambientExpr (p : IEEE.Precision) : Vive.Surface.Expr → Result IEEE.Expression
  | .name t => do
    if t.isDecimal then return .bits (IEEE.ofDecimal p t.text).toNat.toUInt64
    return .input (← inputIndex t.text)
  | .call t ⟨args⟩ => do
    match builtin t.text, args with
    | .convert k, [.name n] => return .convertInput k (← inputIndex n.text)
    | .exponent fn, [x,.name n] => return .mathExponent fn (← ambientExpr p x) (← inputIndex n.text)
    | .integer fn, [x] => return .mathInteger fn (← ambientExpr p x)
    | .unary fn, [x] => return .math1 fn (← ambientExpr p x)
    | .binary fn, [l,r] => return .math2 fn (← ambientExpr p l) (← ambientExpr p r)
    | .select, [test,yes,no] => return choose (← ambientExpr p test) (← ambientExpr p yes) (← ambientExpr p no)
    | .bits, [.literal _ n] => bitConstant p n
    | fn,_ => throw (fn.problem t.text)
  | .unary t arg => do
    if t.text == "!" then return .logicalNot (← ambientExpr p arg)
    unless t.text == "-" do throw "expected unary minus or predicate negation"
    return .neg (← ambientExpr p arg)
  | .binary t l r => do
    let some op := binary? t.text | throw "expected floating addition, subtraction, multiplication or division"
    return op (← ambientExpr p l) (← ambientExpr p r)
  | .literal t _ => do
    unless t.isBase10 do throw "use bits(integer) for a hexadecimal floating representation"
    return .bits (IEEE.ofDecimal p t.text).toNat.toUInt64
  | _ => throw "expected an arithmetic expression over positional floating inputs"
-- The size measure keeps the grammar proofs from unfolding Expr.below for nested argument lists.
termination_by e => sizeOf e

def moreTerms : Surface.Parse (List Surface.Expr) := do
  if ← Surface.accept "," then return (← Surface.Parser.commaList Surface.expression).toList
  return []

def expressions (grouped : Bool) : Surface.Parse (Surface.Expr × List Surface.Expr) := do
  let first ← Surface.expression
  let rest ← if grouped then do
    let xs ← moreTerms
    Surface.expect "]"
    pure xs
    else pure []
  Surface.expect "<eof>"
  return (first,rest)

def readFormulas (allowGroup : Bool) : Surface.Parse (Surface.Expr × List Surface.Expr) := do
  let grouped ← if allowGroup then Surface.accept "[" else pure false
  expressions grouped

def ambientFormulas (p : IEEE.Precision) (source : List String) (allowGroup : Bool) :
    Result (IEEE.Expression × List IEEE.Expression) := do
  let tokens ← Surface.lexFrame "<ambient>" (String.intercalate " " source) 1
  let (first,rest) := (← Surface.Pass.finish (readFormulas allowGroup) {path := "<ambient>",tokens}).1
  return (← ambientExpr p first, ← rest.mapM (ambientExpr p))

end Vive.Source.Ambient
