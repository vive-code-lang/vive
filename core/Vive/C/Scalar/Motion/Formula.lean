-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Scope.References

/-! A total word computation on initialized uint64_t objects. The
    certificate refers to the exact C expression parsed at the
    lexical declaration, including the shift mask and its type. -/
namespace Vive.C.Scalar.Motion

abbrev Ordinary (op : Binary) := op ∈ [Binary.add,.sub,.mul,.band,.bor,.xor]
abbrev Shift (op : Binary) := op = .shl ∨ op = .shr

inductive Formula : Expr → Prop where
  | input (p : Place) : Formula (.load (.outer p))
  | literal (n : Int) (fit : CType.u64.Fits n) : Formula (.literal .u64 n)
  | binary (ordinary : Ordinary op) (lhs : Formula x) (rhs : Formula y) : Formula (.binary op x y)
  | shift (moves : Shift op) (lhs : Formula x) (rhs : Formula y) :
      Formula (.binary op x (.binary .band y (.literal .int 63)))

def Formula.read : (e : Expr) → Option (PLift (Formula e))
  | .load (.outer p) => some ⟨.input p⟩
  | .literal .u64 n => if h : CType.u64.Fits n then some ⟨.literal n h⟩ else none
  | .binary op x (.binary .band y (.literal .int 63)) => do
    if h : Shift op then return ⟨.shift h (← read x).down (← read y).down⟩
    none
  | .binary op x y => do
    if h : Ordinary op then return ⟨.binary h (← read x).down (← read y).down⟩
    none
  | _ => none

def source : Object → Option Place
  | .outer p => some p
  | .temp _ => none

def sources (e : Expr) := (Scoped.references e).filterMap source

structure Memo where
  key : Place
  expr : Expr
  safe : Formula expr
  deriving DecidableEq

def Memo.read : Action → Option Memo
  | .assign (.outer key) e => do return ⟨key,e,(← Formula.read e).down⟩
  | _ => none

def Memo.assign (m : Memo) := Action.assign (.outer m.key) m.expr

end Vive.C.Scalar.Motion
