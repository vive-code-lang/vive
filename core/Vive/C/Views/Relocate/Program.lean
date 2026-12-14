-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Guard
import Vive.C.Views.Relocate.Syntax
import Vive.C.Views.Worker.Blocks

/-! An ordered copy either leaves the last load for a scalar lap,
    or reads the final byte back from the destination and exits. -/
namespace Vive.C.Views.Relocate

def word (vars : Vars) (s : Slots) (p : Scalar.Place) := (word? vars p).bind (readWord s)

def Plan.capture (t : Plan) (vars : Vars) (s : Slots) : Option Job := do
  let len ← word vars s t.laps
  let view ← getView vars s t.view true
  let read ← word vars s t.read
  let write ← word vars s t.write
  return ⟨view,read,write,len,t.down⟩

def Job.skip (j : Job) := j.laps.toNat-1

def Plan.publish (t : Plan) (j : Job) (vars : Vars) (s : Slots) (n : Nat) := do
  let s ← putWord vars s t.laps (j.laps-n.toUInt64)
  let s ← putWord vars s t.write (j.pos j.dst n)
  putWord vars s t.read (j.pos j.src n)

def Plan.front (t : Plan) := if t.down then 3 else 1

def Plan.copied (t : Plan) (j : Job) := match t.terminal? with
  | none => j.skip
  | some _ => j.laps.toNat

def Plan.resume (t : Plan) (j : Job) (w : Worker) (s : Slots) (heap : Heap) : Option Frame := do
  if let some (sample,exit) := t.terminal? then
    let offset := j.low j.dst j.laps.toNat + (if j.down then 0 else j.laps.toNat-1)
    let last ← j.view.load? heap offset.toUInt64
    let s ← putWord w.vars s sample last.toUInt64
    let s ← t.publish j w.vars s j.laps.toNat
    return ⟨exit,s,heap⟩
  let fixed ← t.publish j w.vars s j.skip
  let .running f := Views.run w t.front ⟨t.body,fixed,heap⟩ | none
  return f

def Plan.finish (t : Plan) (j : Job) (w : Worker) (s : Slots) (heap : Heap) : Option Frame :=
  (j.history heap (t.copied j)).bind (fun out => t.resume j w s out.heap)

def Plan.cost (t : Plan) (j : Job) :=
  if t.terminal?.isSome then 7*j.laps.toNat else 7*j.skip + t.front

end Vive.C.Views.Relocate
