-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.ValueType

namespace Vive.Core

/-- Strict scalar ABI, driver scalar ABI, or a target-evaluated loop region. -/
inductive ExpressionPolicy where | strictCall | nativeCall | region | orderedRegion
  deriving Repr, Inhabited, BEq

/-- Materialize a cast in the floating environment or let the native driver inline it. -/
inductive CastEvaluation where | strict | driverInline
  deriving Repr, Inhabited, BEq

/-- Native IEEE operations that observe the caller's floating controls and flags. -/
inductive AmbientOp where
  | fromU32 (p : IEEE.Precision) | fromI32 (p : IEEE.Precision)
  | fromU64 (p : IEEE.Precision) | fromI64 (p : IEEE.Precision)
  | convert (src dst : IEEE.Precision)
  | fromBinary16Bits (evaluation : CastEvaluation) | toBinary16Bits (evaluation : CastEvaluation)
  | binary (p : IEEE.Precision) (op : IEEE.Binary)
  | compare (p : IEEE.Precision) (op : IEEE.Comparison)
  | expression (p : IEEE.Precision) (formula : IEEE.Expression)
  | expressionCall (p : IEEE.Precision) (formula : IEEE.Expression) (policy : ExpressionPolicy)
  | expressionGroup (p : IEEE.Precision) (first second : IEEE.Expression) (rest : List IEEE.Expression)
  | fma (p : IEEE.Precision) | sqrt (p : IEEE.Precision) | rint (p : IEEE.Precision)
  | truncI32 (p : IEEE.Precision) | truncI64 (p : IEEE.Precision) | truncU32 (p : IEEE.Precision) | truncU64 (p : IEEE.Precision)
  deriving Repr, Inhabited

def AmbientOp.regionExpression? : AmbientOp → Option (IEEE.Precision × IEEE.Expression)
  | .expressionCall p formula .region | .expressionCall p formula .orderedRegion => do
    guard ((← formula.resultType.toOption) == .number)
    return (p,formula)
  | _ => none

/-- A recurrence through this expression requests scalar iteration order. -/
def AmbientOp.orderedRegion : AmbientOp → Bool
  | .expressionCall _ _ .orderedRegion => true
  | _ => false

def AmbientOp.driverInline : AmbientOp → Bool
  | .fromBinary16Bits .driverInline | .toBinary16Bits .driverInline => true
  | _ => false

def AmbientOp.argumentKinds : AmbientOp → Result (Array IEEE.InputKind)
  | .fromBinary16Bits _ => pure #[.u64]
  | .toBinary16Bits _ => pure #[.fp .binary32]
  | .fromU32 _ => pure #[.u32] | .fromI32 _ => pure #[.i32]
  | .fromU64 _ => pure #[.u64] | .fromI64 _ => pure #[.i64]
  | .binary p _ | .compare p _ => pure #[.fp p, .fp p]
  | .expression p e | .expressionCall p e _ => e.argumentKinds p
  | .expressionGroup p first second rest => first.argumentKinds p (second :: rest)
  | .fma p => pure #[.fp p, .fp p, .fp p]
  | .convert p _ | .truncI32 p | .truncI64 p | .truncU32 p | .truncU64 p | .rint p | .sqrt p => pure #[.fp p]

def AmbientOp.inputs (op : AmbientOp) : Result (List Ty) := do
  return (← op.argumentKinds).toList.map fun
    | .fp p => .fp p
    | _ => .word

private def expressionResult (p : IEEE.Precision) (e : IEEE.Expression) : Result Ty := do
  return if (← e.resultType) == .number then .fp p else .word

def AmbientOp.outputs : AmbientOp → Result (List Ty)
  | .fromBinary16Bits _ => pure [.fp .binary32]
  | .toBinary16Bits _ => pure [.word]
  | .expression p e | .expressionCall p e _ => return [← expressionResult p e]
  | .expressionGroup p first second rest => (first :: second :: rest).mapM (expressionResult p)
  | .truncI32 _ | .truncI64 _ | .truncU32 _ | .truncU64 _ | .compare .. => pure [.word]
  | .fromU32 p | .fromI32 p | .fromU64 p | .fromI64 p | .convert _ p | .binary p _ |
    .fma p | .sqrt p | .rint p => pure [.fp p]

def AmbientOp.outputNames : AmbientOp → List String
  | .expressionGroup _ _ _ rest => (List.range (rest.length + 2)).map fun i => s!"result{i}"
  | _ => ["result"]

def AmbientOp.signature (op : AmbientOp) : Result (List String) := do
  return ((← op.inputs).zipIdx.map fun (t,i) => s!"x{i}:{t.spelling}") ++
    (op.outputNames.zip (← op.outputs)).map fun (name, ty) => name ++ "?:" ++ ty.spelling

end Vive.Core
