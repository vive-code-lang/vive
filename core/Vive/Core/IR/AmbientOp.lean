-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.IEEE.Formula

/-! Ambient operations and the evaluation policies attached to a native declaration. -/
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

/-- A recurrence through this expression requests scalar iteration order. -/
def AmbientOp.orderedRegion : AmbientOp → Bool
  | .expressionCall _ _ .orderedRegion => true
  | _ => false

def AmbientOp.driverInline : AmbientOp → Bool
  | .fromBinary16Bits .driverInline | .toBinary16Bits .driverInline => true
  | _ => false

end Vive.Core
