-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Entry
import Vive.C.Views.Iteration.Cells

/-! Recover an affine expression from the ordinary source homes
    read by an emitted uint64_t expression. The same reader uses
    identity homes for initializers and reached lanes for reloads. -/
namespace Vive.Core.Native.ViewC.Iteration
open Ordinal (Lane)
open Optimizer.Elision (Variable Form)
open C.Scalar (Expr)
open C.Views (Vars)
open C.Views.Iteration (Memo)

abbrev Lookup := Variable → Option Lane

def unit (v : Variable) : Option Lane := some ⟨.term v,0⟩

inductive Computes (vars : Vars) (get : Lookup) : Expr → Lane → Prop where
  | literal (k : UInt64) : Computes vars get (.literal .u64 k.toNat) (.constant k.toNat)
  | var (home : Ordinal.form? vars e = some (.term v)) (read : get v = some x) : Computes vars get e x
  | add (l : Computes vars get a x) (r : Computes vars get b y) : Computes vars get (.binary .add a b) (x.add y)
  | sub (l : Computes vars get a x) (r : Computes vars get b y) : Computes vars get (.binary .sub a b) (x.add y (-1))
  | shift (a : Computes vars get e x) (k : UInt64) : Computes vars get (.binary .shl e (.binary .band (.literal .u64 k.toNat) (.literal .int 63))) (x.scale (Ordinal.power k).toNat)
  | left (k : UInt64) (a : Computes vars get e x) : Computes vars get (.binary .mul (.literal .u64 k.toNat) e) (x.scale k.toNat)
  | right (a : Computes vars get e x) (k : UInt64) : Computes vars get (.binary .mul e (.literal .u64 k.toNat)) (x.scale k.toNat)

private def value? (e : Expr) : Option {z : UInt64 // .literal .u64 z.toNat = e} :=
  match e with
  | .literal .u64 k => if h : Expr.literal .u64 k.toNat.toUInt64.toNat = .literal .u64 k then some ⟨_,h⟩ else none
  | _ => none

def compute? (vars : Vars) (get : Lookup) : (e : Expr) → Option {x // Computes vars get e x}
  | .binary .add a b => do
    let u ← compute? vars get a
    let v ← compute? vars get b
    return ⟨_,.add u.property v.property⟩
  | .binary .sub a b => do
    let u ← compute? vars get a
    let v ← compute? vars get b
    return ⟨_,.sub u.property v.property⟩
  | .binary .shl a (.binary .band mask (.literal .int 63)) => do
    let k ← value? mask
    let v ← compute? vars get a
    return ⟨_,k.property ▸ Computes.shift v.property k.val⟩
  | .binary .mul a b => do
    if let some k := value? a then
      let v ← compute? vars get b
      return ⟨_,k.property ▸ Computes.left k.val v.property⟩
    let k ← value? b
    let v ← compute? vars get a
    return ⟨_,k.property ▸ Computes.right v.property k.val⟩
  | e => do
    if let some k := value? e then return ⟨_,k.property ▸ Computes.literal (vars:=vars) (get:=get) k.val⟩
    let some f := Ordinal.form? vars e | none
    let [(v,_)] := f.terms | none
    if ok : Ordinal.form? vars e = some (.term v) then
      match found : get v with
      | some x => some ⟨x,.var ok found⟩
      | none => none
    else none

inductive Declared (vars : Vars) : List Memo → List Lane → Prop where
  | nil : Declared vars [] []
  | next {m : Memo} (h : Computes vars unit m.initial x) (rest : Declared vars ms xs) :
      Declared vars (m::ms) ({x with step := m.step.toNat}::xs)

def declared? (vars : Vars) : (xs : List Memo) → Option {ls // Declared vars xs ls}
  | [] => some ⟨_,.nil⟩
  | m::rest => do
    let h ← compute? vars unit m.initial
    let next ← declared? vars rest
    return ⟨_,.next h.property next.property⟩

end Vive.Core.Native.ViewC.Iteration
