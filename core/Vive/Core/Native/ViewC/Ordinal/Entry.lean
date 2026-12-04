-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Ordinal.Capacity

/-! Map the operands of the actual C guard to observations of
    source homes. Scalar thresholds and unrecognized spans are
    unnecessary to the ordinal proof once the guard has succeeded. -/
namespace Vive.Core.Native.ViewC.Ordinal

open Optimizer.Elision (Form Variable)
open C.Scalar (Expr Place)
open C.Views (Vars)
open C.Views.Preheader (Clause Guard)

def place? (vars : Vars) (p : Place) : Option Form :=
  match p with
  | .field v "len" => (C.Views.view? vars v).map fun i => .term (.size i)
  | key => if key = .name "laps" then none else (C.Views.word? vars key).map fun i => .term (.word i)

def form? (vars : Vars) : Expr → Option Form
  | .literal .u64 z => some (.literal z)
  | .load (.outer p) => place? vars p
  | _ => none

def window? (vars : Vars) : Clause → Option Window
  | .window w => do return ⟨w.range,← form? vars w.base,← form? vars w.extent⟩
  | _ => none

structure Binding (vars : Vars) (e : Expr) where
  key : Variable
  value : UInt64
  operand : Expr
  shape : e = .binary .eq operand (.literal .u64 value.toNat)
  home : form? vars operand = some (.term key)

private def operands : Expr → Option (Expr × Int)
  | .binary .eq a (.literal .u64 z) => some (a,z)
  | _ => none

private def binding? (vars : Vars) (e : Expr) : Option (Binding vars e) := do
  let (a,z) ← operands e
  let f ← form? vars a
  let [(v,_)] := f.terms | none
  let w := z.toNat.toUInt64
  if ok : e = .binary .eq a (.literal .u64 w.toNat) ∧ form? vars a = some (.term v) then
    return ⟨v,w,a,ok.1,ok.2⟩
  none

def pin? (vars : Vars) (e : Expr) := (binding? vars e).map fun k => (k.key,k.value)

theorem pin_spec (h : pin? vars e = some (v,k)) :
    ∃ a, e = .binary .eq a (.literal .u64 k.toNat) ∧ form? vars a = some (.term v) := by
  obtain ⟨pair,_,eq⟩ := Option.map_eq_some'.mp h
  cases eq
  exact ⟨_,pair.shape,pair.home⟩

def Schedule.parse? (vars : Vars) (g : Guard) : Option Schedule := do
  let c := C.Views.Preheader.schedule g.count
  let start ← form? vars c.start
  return ⟨start,← form? vars c.limit,C.Views.Preheader.trip c.params,g.after.filterMap (window? vars) ++ capacities vars g start,g.before.filterMap (pin? vars)⟩

end Vive.Core.Native.ViewC.Ordinal
