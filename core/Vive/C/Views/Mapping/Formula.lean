-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Mapping.Method
import Vive.Core.Native.ScalarC.Words
import Vive.Core.SSA.WordFacts.Definitions

/-! Recognize scalar word expressions in a packed kernel. Constants
    and initialized slots supply the operands. Return the exact
    expression represented by the recipe for validation. -/
namespace Vive.C.Views.Mapping.Facts
open Scalar (Expr Place)
open Core.Native.ScalarC.Workers (wordBinary)
open Core.SSA.WordFacts (Known)

inductive Input where
  | literal (v : UInt64)
  | cell (where_ : Place)

def Input.term : Input → Expr
  | .literal n => Counted.constant n
  | .cell var => Counted.operand var

def Input.read : Expr → Option Input
  | .literal .u64 (.ofNat n) => some (.literal n.toUInt64)
  | .load (.outer p) => some (.cell p)
  | _ => none

inductive Operation where
  | full (op : Core.Bin)
  | lowMask

def Operation.bin : Operation → Core.Bin
  | .full f => f
  | .lowMask => .band

def Operation.term (f : Operation) (x y : Expr) : Expr :=
  match f with
  | .full op => wordBinary op x y
  | .lowMask => .binary .band (.cast .u32 x) (.cast .u32 y)

def Operation.valid (f : Operation) (x y : Known) : Bool :=
  match f with
  | .full _ => true
  | .lowMask => x.high.toNat < 2^32 || y.high.toNat < 2^32

inductive Formula where
  | read (x : Input)
  | binary (op : Operation) (x y : Input)

def Formula.term : Formula → Expr
  | .read x => x.term
  | .binary op x y => op.term x.term y.term

private def operation : Scalar.Binary → Option Core.Bin
  | .add => some .add | .sub => some .sub | .mul => some .mul
  | .band => some .band | .bor => some .bor | .xor => some .xor
  | _ => none

private def spec (op : Operation) (x y : Expr) : Option Formula := do
  return .binary op (← Input.read x) (← Input.read y)

private def candidates : Expr → Option Formula
  | .binary .band (.cast .u32 x) (.cast .u32 y) => spec .lowMask x y
  | .binary .shl x (.binary .band y _) => spec (.full .shl) x y
  | .binary .shr x (.binary .band y _) => spec (.full .shr) x y
  | .binary op x y => (operation op).bind fun f => spec (.full f) x y
  | e => (Input.read e).map Formula.read

def read? (e : Expr) : Option {f : Formula // f.term = e} := do
  let f ← candidates e
  if ok : f.term = e then return ⟨f,ok⟩
  none

end Vive.C.Views.Mapping.Facts
