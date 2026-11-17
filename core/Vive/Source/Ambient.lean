-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.Surface.Syntax

/-! Signatures and checked expressions for private native floating declarations. -/
namespace Vive.Source.Ambient

open Vive.Core

private def ambientExpr (p : IEEE.Precision) : Vive.Surface.Expr → Result IEEE.Expression
  | .name t => do
    let some n := (t.text.drop 1).toNat? | throw "expected a positional floating input such as x0"
    unless t.text == "x" ++ toString n do throw "expected a positional floating input such as x0"
    return .input n
  | .call t args => do
    if let some fn := IEEE.mathIndex? IEEE.unaryMath t.text then
      let #[x] := args | throw s!"expected {t.text}(value)"
      return .math1 fn (← ambientExpr p x)
    if let some fn := IEEE.mathIndex? IEEE.binaryMath t.text then
      let #[l,r] := args | throw s!"expected {t.text}(left, right)"
      return .math2 fn (← ambientExpr p l) (← ambientExpr p r)
    if t.text == "select" then
      let #[.binary cmp l r, yes, no] := args | throw "expected select(comparison, yes, no)"
      let some cmp := IEEE.Comparison.ofSymbol? cmp.text | throw "expected a floating comparison"
      return .select cmp (← ambientExpr p l) (← ambientExpr p r) (← ambientExpr p yes) (← ambientExpr p no)
    let #[.literal _ n] := args | throw "expected bits(integer) for a floating constant"
    unless t.text == "bits" do throw "expected bits(integer) for a floating constant"
    let width := if p == .binary32 then 32 else 64
    unless n < 2^width do throw s!"floating constant exceeds {p.spelling} representation"
    return .bits n.toUInt64
  | .unary t arg => do
    unless t.text == "-" do throw "expected unary minus"
    return .neg (← ambientExpr p arg)
  | .binary t l r => do
    let op : IEEE.Binary ← match t.text with
      | "+" => pure .add | "-" => pure .sub | "*" => pure .mul | "/" => pure .div
      | _ => throw "expected floating addition, subtraction, multiplication or division"
    return .binary op (← ambientExpr p l) (← ambientExpr p r)
  | _ => throw "expected an arithmetic expression over positional floating inputs"

private def ambientFormula (p : IEEE.Precision) (source : List String) : Result IEEE.Expression := do
  let parse := do
    let e ← Vive.Surface.expression
    Vive.Surface.expect "<eof>"
    return e
  let tokens ← Vive.Surface.lexFrame "<ambient>" (String.intercalate " " source) 1
  let formula ← ambientExpr p (← Vive.Surface.Pass.finish parse {path := "<ambient>",tokens}).1
  let inputs := formula.inputs
  let mut used := Array.replicate inputs.length false
  for i in inputs do
    if i >= used.size then throw "ambient expression inputs must be numbered consecutively from x0"
    used := used.set! i true
  if (used.toList.dropWhile id).contains true then throw "ambient expression inputs must be numbered consecutively from x0"
  return formula

def operation (spelling : String) (expr : List String) : Result AmbientOp := do
  match spelling with
    | "f32.expr" => do pure (.expression .binary32 (← ambientFormula .binary32 expr))
    | "f64.expr" => do pure (.expression .binary64 (← ambientFormula .binary64 expr))
    | "f32.call_expr" | "f32.native_expr" | "f32.region_expr" => do
      pure (.expressionCall .binary32 (← ambientFormula .binary32 expr) (policy spelling))
    | "f64.call_expr" | "f64.native_expr" | "f64.region_expr" => do
      pure (.expressionCall .binary64 (← ambientFormula .binary64 expr) (policy spelling))
    | _ => do
      let some op := AmbientOp.operation? spelling | throw s!"unknown ambient instruction '{spelling}'"
      unless expr.isEmpty do throw s!"unexpected operands after '{spelling}'"
      pure op
where
  policy (s : String) : ExpressionPolicy :=
    if s.endsWith ".call_expr" then .strictCall else if s.endsWith ".region_expr" then .region else .nativeCall

def signature (op : AmbientOp) : List String :=
  ["in"] ++ op.signature ++ ["ok", "=", "result", "err", "="]

end Vive.Source.Ambient
