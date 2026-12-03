-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Scope.References
import Vive.C.Scalar.SignedShift

/-! A total word computation on initialized uint64_t objects. The
    certificate refers to the exact C expression parsed at the
    lexical declaration, including the shift mask and its type. -/
namespace Vive.C.Scalar.Motion

abbrev Ordinary (op : Binary) := op ∈ [Binary.add,.sub,.mul,.band,.bor,.xor]
abbrev Comparison (op : Binary) := op ∈ [Binary.lt,.le,.gt,.ge,.eq,.ne]
abbrev Shift (op : Binary) := op = .shl ∨ op = .shr

inductive Formula : Expr → Prop where
  | input (p : Place) : Formula (.load (.outer p))
  | literal (n : Int) (fit : CType.u64.Fits n) : Formula (.literal .u64 n)
  | binary (ordinary : Ordinary op) (lhs : Formula x) (rhs : Formula y) : Formula (.binary op x y)
  | signed (width : Core.IR.WordWidth) (lhs : Formula x) (rhs : Formula y) : Formula (SignedShift.word width x y)
  | choose (cmp : Comparison op) (left : Formula a) (right : Formula b) (yes : Formula x) (no : Formula y) :
      Formula (.cond (.binary op a b) x y)
  | shift (moves : Shift op) (lhs : Formula x) (rhs : Formula y) :
      Formula (.binary op x (.binary .band y (.literal .int 63)))

private def signed? (term : Expr) (w : Core.IR.WordWidth) (left : Formula x) (right : Formula y) :
    Option (PLift (Formula term)) :=
  if h : SignedShift.word w x y = term then some ⟨h ▸ Formula.signed w left right⟩ else none

def Formula.read : (e : Expr) → Option (PLift (Formula e))
  | .load (.outer p) => some ⟨.input p⟩
  | .literal .u64 n => if h : CType.u64.Fits n then some ⟨.literal n h⟩ else none
  | .cast _ (.cast (.fixed r) (.binary .shr (.cast _ (.cast _ (.cast _ x))) (.cast _ (.binary .band (.cast _ y) _)))) => do
    signed? _ r.width (← read x).down (← read y).down
  | .cond (.binary op a b) x y => do
    if h : Comparison op then return ⟨.choose h (← read a).down (← read b).down (← read x).down (← read y).down⟩
    none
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
