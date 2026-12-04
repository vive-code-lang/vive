-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.Guard
import Vive.C.Views.Relocate.Syntax
import Vive.C.Views.Worker.Blocks

/-! The fast loop copies all but its final byte. Run the ordinary
    labelled prefix up to and including that last load, where the
    two paths agree on the previous sample slot as well. -/
namespace Vive.C.Views.Relocate

def word (vars : Vars) (s : Slots) (p : Scalar.Place) := (word? vars p).bind (readWord s)

def Plan.capture (t : Plan) (vars : Vars) (s : Slots) : Option Job := do
  let len ← word vars s t.laps
  let view ← getView vars s t.view true
  let read ← word vars s t.read
  let write ← word vars s t.write
  return ⟨view,read,write,len,t.down⟩

def Job.skip (j : Job) := j.laps.toNat-1

def Plan.publish (t : Plan) (j : Job) (vars : Vars) (s : Slots) := do
  let s ← putWord vars s t.laps (j.laps-j.skip.toUInt64)
  let s ← putWord vars s t.write (j.pos j.dst j.skip)
  putWord vars s t.read (j.pos j.src j.skip)

def Plan.front (t : Plan) := if t.down then 3 else 1

def Plan.finish (t : Plan) (j : Job) (w : Worker) (s : Slots) (heap : Heap) : Option Frame := do
  let out ← j.history heap j.skip
  let fixed ← t.publish j w.vars s
  let .running f := Views.run w t.front ⟨t.body,fixed,out.heap⟩ | none
  return f

def Plan.cost (t : Plan) (j : Job) := 7*j.skip + t.front

end Vive.C.Views.Relocate
