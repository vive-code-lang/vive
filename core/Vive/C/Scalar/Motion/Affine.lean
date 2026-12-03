-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Linear
import Vive.Core.Optimize.Loops.Linear
import Vive.Core.Native.ScalarC.Words

/-! Read an ordinary C expression as an affine function of a given
    word. Use the same coefficient algebra as Core loop analysis.
    The proof identifies the actual expression at each operation. -/
namespace Vive.C.Scalar.Motion
open Core.Native.ScalarC.Workers (wordBinary)

abbrev Form := Core.Loops.Linear
def slope (f : Form) := if f.atom.isSome then f.scale else 0
def atom : Form := ⟨some (.input 0),1,0⟩
def fixed (v : UInt64) : Form := ⟨none,0,v⟩

inductive Affine (base : Place) : Expr → Form → Prop where
  | atom : Affine base (.load (.outer base)) Motion.atom
  | fixed (v : UInt64) : Affine base (literal v) (Motion.fixed v)
  | binary (f : Core.IR.Bin) (left : Affine base x l) (right : Affine base y r) (op : Vive.Core.Loops.Linear.binary f l r = some v) :
      Affine base (wordBinary f x y) v

private abbrev Parsed (p : Place) (e : Expr) := {v : Form // Affine p e v}

private def join (fn : Core.IR.Bin) (lhs : Parsed p x) (rhs : Parsed p y) : Option (Parsed p (wordBinary fn x y)) :=
  match op : Vive.Core.Loops.Linear.binary fn lhs.val rhs.val with
  | some z => some ⟨z,.binary fn lhs.property rhs.property op⟩
  | none => none

def Affine.parse (p : Place) : (e : Expr) → Option (Parsed p e)
  | .load (.outer x) => if h : p = x then some ⟨Motion.atom,by cases h; exact .atom⟩ else none
  | .literal ty n =>
    let v := n.toNat.toUInt64
    if h : literal v = .literal ty n then some ⟨Motion.fixed v,h ▸ Affine.fixed (base := p) v⟩ else none
  | .binary .add x y => do join .add (← parse p x) (← parse p y)
  | .binary .sub x y => do join .sub (← parse p x) (← parse p y)
  | .binary .mul x y => do join .mul (← parse p x) (← parse p y)
  | .binary .shl x (.binary .band y (.literal .int 63)) => do join .shl (← parse p x) (← parse p y)
  | _ => none

inductive Equivalent : Memo → Expr → Prop where
  | linear (f : Linear) (read : Affine f.base e q) (same : slope q = f.scale ∧ q.offset = f.offset) :
      Equivalent f.memo e

def equivalent? (m : Memo) (want : Expr) : Option (PLift (Equivalent m want)) := do
  let f ← Linear.read? m
  let out ← Affine.parse f.base want
  if h : f.memo = m ∧ slope out.val = f.scale ∧ out.val.offset = f.offset then
    return ⟨h.1 ▸ Equivalent.linear f out.property h.2⟩
  none

end Vive.C.Scalar.Motion
