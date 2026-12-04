-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Syntax

/-! Read each conjunct of the affine envelope. A term can
    constrain a constant extent, a byte origin or all strides
    up to the last column. -/
namespace Vive.C.Views.Affine.Parser
open Scalar (Place Expr)
open Counted (constant operand)

private def uint : Expr → Option UInt64
  | .literal .u64 (.ofNat n) => if n < UInt64.size then some n.toUInt64 else none
  | _ => none

def limit : Expr → Option Limit
  | .load (.outer p) => some (.slot p)
  | x => (uint x).map .number

private def extent : Expr → Option Extent
  | .binary .sub (.load (.outer (.field p "len"))) n => return ⟨p,← uint n⟩
  | _ => none

private def room : Expr → Option (Extent × Option Place)
  | .binary .sub x (.load (.outer base)) => return (← extent x,some base)
  | x => return (← extent x,none)

private def columns := operand (.name "aff_columns")
private def last := Expr.binary .sub columns (constant 1)

private def nonzero (e : Expr) := (uint e).filter (· != 0)

private def division : Expr → Option UInt64
  | .binary .div x n => if x == last then nonzero n else none
  | x => if x == last then some 1 else none

def term : Expr → Option Term
  | .binary .ge (.load (.outer (.field v "len"))) n => return .minimum ⟨v,← uint n⟩
  | .binary .le (.load (.outer key)) e => return .base (← extent e) key
  | .binary .le whole (.binary .div bytes stride) => do
    let (v,b) ← room bytes
    return .travel ⟨v,b,← nonzero stride,← division whole⟩
  | _ => none

private def terms : Expr → List Expr
  | .andAlso x y => terms x ++ terms y
  | e => [e]

def tests (count : Limit) (e : Expr) : Option Guard := do
  let .binary .eq (.load (.outer key)) z :: tail := terms e | none
  guard (z == constant 0)
  let pos := tail.head? == some (.binary .gt columns (constant 0))
  return ⟨key,count,pos,← (if pos then tail.tail else tail).mapM term⟩

end Vive.C.Views.Affine.Parser
