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

abbrev Homes := C.Scalar.Object → Option Lane

def home (vars : Vars) (key : C.Scalar.Object) : Option {v // Ordinal.form? vars (.load key) = some (.term v)} := do
  let f ← Ordinal.form? vars (.load key)
  let [(v,_)] := f.terms | none
  if h : Ordinal.form? vars (.load key) = some (.term v) then some ⟨v,h⟩ else none

def homes (vars : Vars) (get : Lookup) : Homes := fun key => (home vars key).bind (fun v => get v.val)

inductive Computes (get : Homes) : Expr → Lane → Prop where
  | literal (k : UInt64) : Computes get (.literal .u64 k.toNat) (.constant k.toNat)
  | var (read : get key = some x) : Computes get (.load key) x
  | add (l : Computes get a x) (r : Computes get b y) : Computes get (.binary .add a b) (x.add y)
  | sub (l : Computes get a x) (r : Computes get b y) : Computes get (.binary .sub a b) (x.add y (-1))
  | shift (a : Computes get e x) (k : UInt64) : Computes get (.binary .shl e (.binary .band (.literal .u64 k.toNat) (.literal .int 63))) (x.scale (Ordinal.power k).toNat)
  | left (k : UInt64) (a : Computes get e x) : Computes get (.binary .mul (.literal .u64 k.toNat) e) (x.scale k.toNat)
  | right (a : Computes get e x) (k : UInt64) : Computes get (.binary .mul e (.literal .u64 k.toNat)) (x.scale k.toNat)

private def value? (e : Expr) : Option {z : UInt64 // .literal .u64 z.toNat = e} :=
  match e with
  | .literal .u64 k => if h : Expr.literal .u64 k.toNat.toUInt64.toNat = .literal .u64 k then some ⟨_,h⟩ else none
  | _ => none

def compute? (get : Homes) : (e : Expr) → Option {x // Computes get e x}
  | .binary .add a b => do
    let u ← compute? get a
    let v ← compute? get b
    return ⟨_,.add u.property v.property⟩
  | .binary .sub a b => do
    let u ← compute? get a
    let v ← compute? get b
    return ⟨_,.sub u.property v.property⟩
  | .binary .shl a (.binary .band mask (.literal .int 63)) => do
    let k ← value? mask
    let v ← compute? get a
    return ⟨_,k.property ▸ Computes.shift v.property k.val⟩
  | .binary .mul a b => do
    if let some k := value? a then
      let v ← compute? get b
      return ⟨_,k.property ▸ Computes.left k.val v.property⟩
    let k ← value? b
    let v ← compute? get a
    return ⟨_,k.property ▸ Computes.right v.property k.val⟩
  | .load key =>
    match found : get key with
    | some x => some ⟨x,.var found⟩
    | none => none
  | e => do
    let k ← value? e
    return ⟨_,k.property ▸ Computes.literal (get:=get) k.val⟩

end Vive.Core.Native.ViewC.Iteration
