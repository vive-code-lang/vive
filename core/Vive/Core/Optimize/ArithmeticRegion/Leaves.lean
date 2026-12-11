-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.AmbientSignature

namespace Vive.Core.Optimizer.ArithmeticRegion

inductive Leaf where
  | expression (precision : IEEE.Precision) (formula : IEEE.Expression) (kinds : Array IEEE.InputKind) (ordered : Bool)
  | fromWord
  | convert (src dst : IEEE.Precision)
  deriving Inhabited

def Leaf.integerOperands (leaf : Leaf) (actuals : List Nat) : List (Nat × IEEE.InputKind) :=
  match leaf with
  | .expression _ _ kinds _ => (actuals.zip kinds.toList).filter fun a => !(a.2 matches .fp _)
  | .fromWord => actuals.head?.toList.map fun i => (i, .u32)
  | .convert .. => []

private def arithmetic : IEEE.Expression → Bool
  | .input _ | .bits _ | .convertInput .. => true
  | .neg x => arithmetic x
  | .binary _ x y => arithmetic x && arithmetic y
  | _ => false

def Leaf.ofAmbient? (op : AmbientOp) : Option Leaf := do
  match op with
  | .fromU32 .binary64 => return .fromWord
  | .convert src dst => return .convert src dst
  | .expressionCall p (.compare cmp x y) .region =>
    guard (arithmetic x && arithmetic y)
    return .expression p (.compare cmp x y) (← op.argumentKinds.toOption) false
  | _ =>
    let (precision, formula) ← op.regionExpression?
    guard (arithmetic formula)
    return .expression precision formula (← op.argumentKinds.toOption) op.orderedRegion

end Vive.Core.Optimizer.ArithmeticRegion
