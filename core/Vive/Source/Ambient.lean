-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.AmbientSignature
import Vive.Source.Ambient.Formula
import Vive.Source.Signature.Types

/-! Signatures and checked expressions for private native floating declarations. -/
namespace Vive.Core

def AmbientOp.parts? (spelling : String) : Option (IEEE.Precision × String) :=
  match spelling.splitOn "." with
  | ["f32",name] => some (.binary32,name)
  | ["f64",name] => some (.binary64,name)
  | _ => none

def AmbientOp.primitive? (p : IEEE.Precision) (name : String) : Option AmbientOp := do
  match name with
  | "from_f16_bits" => if p == .binary32 then some (.fromBinary16Bits .strict) else none
  | "to_f16_bits" => if p == .binary32 then some (.toBinary16Bits .strict) else none
  | "native_from_f16_bits" => if p == .binary32 then some (.fromBinary16Bits .driverInline) else none
  | "native_to_f16_bits" => if p == .binary32 then some (.toBinary16Bits .driverInline) else none
  | "add" => some (.binary p .add)
  | "sub" => some (.binary p .sub)
  | "mul" => some (.binary p .mul)
  | "div" => some (.binary p .div)
  | "mul_add" => some (.expression p (.binary .add (.binary .mul (.input 0) (.input 1)) (.input 2)))
  | "max_first" => some (.expression p (.select .lt (.input 0) (.input 1) (.input 1) (.input 0)))
  | "min_first" => some (.expression p (.select .lt (.input 1) (.input 0) (.input 1) (.input 0)))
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
  | _ => match IEEE.builtin? name with
    | some (.convert .u32) => some (.fromU32 p)
    | some (.convert .i32) => some (.fromI32 p)
    | some (.convert .u64) => some (.fromU64 p)
    | some (.convert .i64) => some (.fromI64 p)
    | some (.convert (.fp src)) => if src == p then none else some (.convert src p)
    | some (.integer fn) => some (.expressionCall p (.mathInteger fn (.input 0)) .nativeCall)
    | some (.unary fn) => some (.expression p (.math1 fn (.input 0)))
    | some (.binary fn) => some (.expression p (.math2 fn (.input 0) (.input 1)))
    | _ => none

def AmbientOp.operation? (spelling : String) : Option AmbientOp := do
  let (p,name) ← AmbientOp.parts? spelling
  AmbientOp.primitive? p name

end Vive.Core

namespace Vive.Source.Ambient

open Vive.Core

def formulaCall (p : IEEE.Precision) (policy : ExpressionPolicy) (words : List String) : Result AmbientOp := do
  let (first, rest) ← ambientFormulas p words (policy == .nativeCall)
  match rest with
  | [] => return .expressionCall p first policy
  | second :: more => return .expressionGroup p first second more

def operation (spelling : String) (words : List String) : Result AmbientOp := do
  let some (p,name) := AmbientOp.parts? spelling | throw s!"unknown ambient instruction '{spelling}'"
  match name with
  | "expr" => return .expression p (← ambientFormulas p words false).1
  | "call_expr" => formulaCall p .strictCall words
  | "native_expr" => formulaCall p .nativeCall words
  | "region_expr" =>
    match words with
    | "ordered" :: rest => formulaCall p .orderedRegion rest
    | _ => formulaCall p .region words
  | _ =>
    let some op := AmbientOp.primitive? p name | throw s!"unknown ambient instruction '{spelling}'"
    unless words.isEmpty do throw s!"unexpected operands after '{spelling}'"
    pure op

def signature (op : AmbientOp) : Result Signature := do
  let slot := fun (ty : Ty) name live => Field.slot {name,type := some ty.spelling,live}
  let args := (← op.inputs).zipIdx.map fun (t,i) => slot t s!"x{i}" true
  let names := op.outputNames
  let results := (names.zip (← op.outputs)).map fun (n,t) => slot t n false
  return {entry := args ++ results,ok := ⟨true,names⟩,err := ⟨true,[]⟩}

end Vive.Source.Ambient
