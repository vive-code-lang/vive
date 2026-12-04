-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Syntax
import Vive.C.Views.Worker.Variables

/-! Evaluate the unsigned tests of the column preheader in source
    order, reading the same initial values as the emitted code. -/
namespace Vive.C.Views.Affine
open Scalar (Place)

inductive Key where
  | slot (p : Place)
  | length (p : Place)
  deriving DecidableEq, Repr

def Key.home (key : Key) (vars : Vars) := match key with
  | .slot p => word? vars p
  | .length p => view? vars p

def Key.get (key : Key) (vars : Vars) (s : Slots) : Option UInt64 := match key with
  | .slot p => (word? vars p).bind (readWord s)
  | .length p => (getView vars s p).map Descriptor.len

def Limit.keys : Limit → List Key
  | .slot p => [.slot p]
  | .number _ => []

def Limit.get (l : Limit) (vars : Vars) (s : Slots) := match l with
  | .slot p => (Key.slot p).get vars s
  | .number n => some n

def Term.keys : Term → List Key
  | .minimum e => [.length e.view]
  | .base e k => [.length e.view,.slot k]
  | .travel r => .length r.view :: (r.base.toList.map Key.slot)

def Guard.kept (g : Guard) := g.count.keys ++ g.spans.flatMap Term.keys

def extent (k : Extent) (vars : Vars) (s : Slots) := (Key.length k.view).get vars s

def origin (p : Option Place) (vars : Vars) (s : Slots) := p.elim (some 0) (fun v => (Key.slot v).get vars s)

def Term.run (t : Term) (vars : Vars) (s : Slots) (n : UInt64) : Option Bool := do
  match t with
  | .minimum e => return (← extent e vars s) ≥ e.minimum
  | .base e k => return (← (Key.slot k).get vars s) ≤ (← extent e vars s) - e.minimum
  | .travel r =>
    let len ← extent r.toExtent vars s
    let base ← origin r.base vars s
    return (n-1)/r.divisor ≤ ((len-r.minimum)-base)/r.step

def terms (vars : Vars) (s : Slots) (n : UInt64) : List Term → Option Bool
  | [] => some true
  | t::ts => do
    if ← t.run vars s n then terms vars s n ts else some false

def Guard.open? (p : Guard) (vars : Vars) (s : Slots) : Option (Option UInt64) := do
  let n ← p.count.get vars s
  let i ← (Key.slot p.cursor).get vars s
  if i ≠ 0 ∨ (p.positive ∧ n=0) then return none
  if ← terms vars s n p.spans then return some n else return none

end Vive.C.Views.Affine
