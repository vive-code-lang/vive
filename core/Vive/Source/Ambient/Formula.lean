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

def problem (n : String) : Option IEEE.Builtin → String
  | some (.convert _) => s!"expected {n}(positional input)"
  | some (.exponent _) => s!"expected {n}(value, signed-i32 input)"
  | some (.integer _) | some (.unary _) => s!"expected {n}(value)"
  | some (.binary _) => s!"expected {n}(left, right)"
  | some .select => "expected select(condition, yes, no)"
  | _ => "expected bits(integer) for a floating constant"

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
    match IEEE.builtin? t.text, args with
    | some (.convert k), [.name n] => return .convertInput k (← inputIndex n.text)
    | some (.exponent fn), [x,.name n] => return .mathExponent fn (← ambientExpr p x) (← inputIndex n.text)
    | some (.integer fn), [x] => return .mathInteger fn (← ambientExpr p x)
    | some (.unary fn), [x] => return .math1 fn (← ambientExpr p x)
    | some (.binary fn), [l,r] => return .math2 fn (← ambientExpr p l) (← ambientExpr p r)
    | some .select, [test,yes,no] => return choose (← ambientExpr p test) (← ambientExpr p yes) (← ambientExpr p no)
    | some .bits, [.literal _ n] => bitConstant p n
    | fn,_ => throw (problem t.text fn)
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
  let tokens ← Surface.lex "<ambient>" (String.intercalate " " source) 1
  let (first,rest) := (← Surface.Pass.finish (readFormulas allowGroup) {path := "<ambient>",tokens}).1
  return (← ambientExpr p first, ← rest.mapM (ambientExpr p))

end Vive.Source.Ambient
