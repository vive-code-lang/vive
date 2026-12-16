-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Linear
import Vive.C.Scalar.Motion.Facts
import Vive.Core.Optimize.Loops.Linear
import Vive.C.Scalar.WordExpressions

/-! Read an ordinary C expression as an affine function of a given
    word. Each available equation supplies coefficients for its
    destination, without duplicating a shared expression tree. -/
namespace Vive.C.Scalar.Motion
open WordExpressions (wordBinary)

abbrev Form := Core.Loops.Linear
def slope (f : Form) := if f.atom.isSome then f.scale else 0
def atom : Form := ⟨some (.input 0),1,0⟩
def fixed (v : UInt64) : Form := ⟨none,0,v⟩

inductive Affine (base : Place) (known : Need) : Expr → Form → Prop where
  | atom : Affine base known (.load (.outer base)) Motion.atom
  | fixed (v : UInt64) : Affine base known (literal v) (Motion.fixed v)
  | saved (hit : m ∈ known.saved) (form : Affine base known m.expr q) : Affine base known (.load (.outer m.key)) q
  | copied (hit : m ∈ known.saved) (form : Affine base known (.load (.outer m.key)) q) :
      Affine base known m.expr q
  | binary (f : Core.IR.Bin) (left : Affine base known x l) (right : Affine base known y r)
      (op : Vive.Core.Loops.Linear.binary f l r = some v) : Affine base known (wordBinary f x y) v

private abbrev Parsed (p : Place) (n : Need) (e : Expr) := {v : Form // Affine p n e v}
private abbrev Table p n := List ((key : Place) × Parsed p n (.load (.outer key)))

private def join (fn : Core.IR.Bin) (lhs : Parsed p n x) (rhs : Parsed p n y) : Option (Parsed p n (wordBinary fn x y)) :=
  match op : Vive.Core.Loops.Linear.binary fn lhs.val rhs.val with
  | some z => some ⟨z,.binary fn lhs.property rhs.property op⟩
  | none => none

private def read (tbl : Table p n) : (e : Expr) → Option (Parsed p n e)
  | .load (.outer x) =>
    if h : p = x then some ⟨Motion.atom,by cases h; exact .atom⟩ else
      tbl.findSome? fun ⟨key,q⟩ => if eq : key = x then some (eq ▸ q) else none
  | .literal ty v =>
    let x := v.toNat.toUInt64
    if h : literal x = .literal ty v then some ⟨Motion.fixed x,h ▸ Affine.fixed (base := p) (known := n) x⟩ else none
  | .binary .add x y => do join .add (← read tbl x) (← read tbl y)
  | .binary .sub x y => do join .sub (← read tbl x) (← read tbl y)
  | .binary .mul x y => do join .mul (← read tbl x) (← read tbl y)
  | .binary .shl x (.binary .band y (.literal .int 63)) => do join .shl (← read tbl x) (← read tbl y)
  | _ => none

private def insert (tbl : Table p n) (m : {x // x ∈ n.saved}) : Table p n :=
  match read tbl m.val.expr with
  | none =>
    match eq : m.val.expr with
    | .load (.outer dst) =>
      match read tbl (.load (.outer m.val.key)) with
      | some q => ⟨dst,q.val,eq ▸ Affine.copied m.property q.property⟩ :: tbl
      | none => tbl
    | _ => tbl
  | some q => ⟨m.val.key,q.val,.saved m.property q.property⟩ :: tbl

def Affine.parse (p : Place) (n : Need) (e : Expr) : Option (Parsed p n e) :=
  read [] e <|> read (n.saved.attach.foldl insert []) e

inductive Equivalent (n : Need) : Memo → Expr → Prop where
  | linear (f : Linear) (read : Affine f.base n e q) (same : slope q = f.scale ∧ q.offset = f.offset) :
      Equivalent n f.memo e

def equivalent? (n : Need) (m : Memo) (want : Expr) : Option (PLift (Equivalent n m want)) := do
  let f ← Linear.read? m
  let out ← Affine.parse f.base n want
  if h : f.memo = m ∧ slope out.val = f.scale ∧ out.val.offset = f.offset then
    return ⟨h.1 ▸ Equivalent.linear f out.property h.2⟩
  none

end Vive.C.Scalar.Motion
