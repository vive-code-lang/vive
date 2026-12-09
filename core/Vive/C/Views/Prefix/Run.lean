-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Prefix.Read

/-! Count the fallback labels of each complete iteration. After
    the last vector resume the actual scalar worker until its
    private sample and update objects are overwritten or it returns. -/
namespace Vive.C.Views.Prefix

private def elapsedBy (cost : UInt64 → Nat) (i : UInt64) : Nat → Nat
  | 0 => 0
  | n+1 => elapsedBy cost i n + cost (i+n.toUInt64)

/-- Measure the path through the checked continuation. Only
    the test for ordinal zero can change its length. -/
def Plan.cost (p : Plan) (w : Worker) : UInt64 → Nat :=
  if p.start = .carry then fun _ => 8
  else if p.firstJumps w then fun _ => 9
  else fun i => if i = 0 then 8 else 10

def Plan.elapsed (p : Plan) (w : Worker) := elapsedBy (p.cost w)

theorem Plan.elapsed_zero (p : Plan) (w : Worker) (i) : p.elapsed w i 0 = 0 := rfl
theorem Plan.elapsed_next (p : Plan) (w : Worker) (i n) :
    p.elapsed w i (n+1) = p.elapsed w i n + p.cost w (i+n.toUInt64) := rfl

def tail (w : Worker) (f : Frame) : Nat → Nat × Status
  | 0 => (0,.running f)
  | n+1 => match step w f with
    | .running next => let (k,r) := tail w next n; (k+1,r)
    | r => (1,r)

def Plan.run (p : Plan) (w : Worker) (f : Frame) (enabled : Bool) : Option (Option (Nat × Status)) := do
  let get := lookup w.vars f.slots
  let lo ← Views.value get (Lanes.word p.window.cursor)
  let end_ ← Views.value get p.window.limit.expr
  if !p.window.test lo end_ then return none
  let d ← getView w.vars f.slots p.window.source true
  let tiles := (p.window.count lo end_ d.len).toNat / 16
  if !enabled || tiles == 0 then return none
  let z ← Views.value get (Lanes.word p.state)
  if ¬ p.eligible lo z then return none
  let (out,idx,final_) ← p.tiles d f.heap lo z tiles
  let slots ← putWord w.vars f.slots p.window.cursor idx
  let slots ← putWord w.vars slots p.state final_
  let (more,status) := tail w ⟨p.fallback,slots,out⟩ (if p.start = .carry then 4 else 5)
  return some (p.elapsed w lo (tiles*16) + more,status)

end Vive.C.Views.Prefix
