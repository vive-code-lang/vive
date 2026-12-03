-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Motion.Produced

/-! A public local can receive an earlier cached value before the
    loop reuses another expression that depends on that value. Keep
    the copy as a second equation for the same private object. -/
namespace Vive.C.Scalar.Motion

def Memo.copy (key dst : Place) : Memo := ⟨key,.load (.outer dst),.input dst⟩

def Memo.direct (m : Memo) :=
  match m.expr with
  | .load (.outer _) => true
  | _ => false

def copied? (w : Worker) : Block → Option Memo
  | .transfer ⟨[],[.assign (.outer dst) (.load (.outer key))],_⟩ =>
    if (w.vars[w.address dst]?).map Variable.ty = some .u64 ∧ w.address dst ≠ w.address key then
      some (.copy key dst)
    else none
  | _ => none

abbrev Copied (w : Worker) (b : Block) (n : Need) (m : Memo) :=
  copied? w b = some m ∧ m.key ∈ n.saved.map Memo.key

def Need.previous (n : Need) (p : Place) (filter : Memo → Bool) :=
  n.saved.find? fun m => m.key == p && filter m

def Need.substitute (n : Need) : Expr → Expr
  | .load (.outer p) =>
    match n.previous p Memo.direct with
    | some m => m.expr
    | none => .load (.outer p)
  | .cast t x => .cast t (n.substitute x)
  | .wordExtreme greater x y => .wordExtreme greater (n.substitute x) (n.substitute y)
  | .wordSelect c x y => .wordSelect (n.substitute c) (n.substitute x) (n.substitute y)
  | .binary op x y => .binary op (n.substitute x) (n.substitute y)
  | e => e

def copyRequests (w : Worker) (expressions : List Memo) : Requests Memo :=
  let keys := expressions.map Memo.key
  let copies := (w.blocks.filterMap (copied? w ·.2)).filter (fun m => keys.contains m.key)
  let seeds := w.blocks.filterMap fun (pc,b) => do
    let reload ← copied? w b
    let m ← expressions.find? (·.key == reload.key)
    let needs := (sources m.expr).filterMap fun dep => copies.find? (·.key == dep)
    guard (!needs.isEmpty)
    return (pc,needs)
  requirements w (fun b _ m => copied? w b == some m) seeds

end Vive.C.Scalar.Motion
