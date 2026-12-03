-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Ambient.Formula

/-! Signatures and checked expressions for private native floating declarations. -/
namespace Vive.Core

def AmbientOp.operation? (spelling : String) : Option AmbientOp := do
  let [ty, name] := spelling.splitOn "." | none
  let p : IEEE.Precision ← match ty with
    | "f32" => some .binary32
    | "f64" => some .binary64
    | _ => none
  match name with
  | "from_u32" => some (.fromU32 p)
  | "from_i32" => some (.fromI32 p)
  | "from_u64" => some (.fromU64 p)
  | "from_i64" => some (.fromI64 p)
  | "from_f16_bits" | "to_f16_bits" | "native_from_f16_bits" | "native_to_f16_bits" =>
    guard (p == .binary32)
    let evaluation := if name.startsWith "native_" then CastEvaluation.driverInline else .strict
    return if name.endsWith "from_f16_bits" then .fromBinary16Bits evaluation else .toBinary16Bits evaluation
  | "from_f32" => if p == .binary64 then some (.convert .binary32 p) else none
  | "from_f64" => if p == .binary32 then some (.convert .binary64 p) else none
  | "add" => some (.binary p .add)
  | "sub" => some (.binary p .sub)
  | "mul" => some (.binary p .mul)
  | "div" => some (.binary p .div)
  | "mul_add" => some (.expression p (.binary .add (.binary .mul (.input 0) (.input 1)) (.input 2)))
  | "lt" => some (.compare p .lt)
  | "le" => some (.compare p .le)
  | "gt" => some (.compare p .gt)
  | "ge" => some (.compare p .ge)
  | "eq" => some (.compare p .eq)
  | "ne" => some (.compare p .ne)
  | "sqrt" => some (.sqrt p)
  | "fma" => some (.fma p)
  | "rint" => some (.rint p)
  | "trunc_i32" => some (.truncI32 p)
  | "trunc_i64" => some (.truncI64 p)
  | "trunc_u32" => some (.truncU32 p)
  | "trunc_u64" => some (.truncU64 p)
  | _ =>
    if let some fn := IEEE.mathIndex? IEEE.integerMath name then
      some (.expressionCall p (.mathInteger fn (.input 0)) .nativeCall)
    else if let some fn := IEEE.mathIndex? IEEE.unaryMath name then
      some (.expression p (.math1 fn (.input 0)))
    else if let some fn := IEEE.mathIndex? IEEE.binaryMath name then
      some (.expression p (.math2 fn (.input 0) (.input 1)))
    else none

end Vive.Core

namespace Vive.Source.Ambient

open Vive.Core

def operation (spelling : String) (expr : List String) : Result AmbientOp := do
  match spelling with
    | "f32.expr" | "f64.expr" =>
      let p := precision spelling
      return .expression p (← ambientFormulas p expr false).1
    | "f32.call_expr" | "f32.native_expr" | "f32.region_expr" |
      "f64.call_expr" | "f64.native_expr" | "f64.region_expr" =>
      let p := precision spelling
      let (policy, tokens) := if spelling.endsWith ".region_expr" then
        match expr with
        | "ordered" :: tokens => (ExpressionPolicy.orderedRegion, tokens)
        | _ => (.region, expr)
      else if spelling.endsWith ".call_expr" then (.strictCall, expr) else (.nativeCall, expr)
      let (first, rest) ← ambientFormulas p tokens (policy == .nativeCall)
      match rest with
      | [] => return .expressionCall p first policy
      | second :: more => return .expressionGroup p first second more
    | _ => do
      let some op := AmbientOp.operation? spelling | throw s!"unknown ambient instruction '{spelling}'"
      unless expr.isEmpty do throw s!"unexpected operands after '{spelling}'"
      pure op
where
  precision (s : String) := if s.startsWith "f32." then IEEE.Precision.binary32 else .binary64

def signature (op : AmbientOp) : Result (List String) := do
  return ["in"] ++ (← op.signature) ++ ["ok", "="] ++ op.outputNames ++ ["err", "="]

end Vive.Source.Ambient
