-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception

import Vive.C.Views.Copy.Bytes
import Vive.C.Views.Copy.Syntax
import Vive.C.Views.Worker.Blocks

/-! The size_t expressions in the byte map divide by one. Evaluation
    captures both descriptors and the byte count. The helper's bytes
    are modeled in increasing offset order. Its temporary value is
    also the final value of the fallback's two private byte slots. -/
namespace Vive.C.Views.Copy
open Scalar (Place)

def word (vars : Vars) (s : Slots) (v : String) := (word? vars (.name v)).bind (readWord s)

def Plan.open? (t : Plan) (vars : Vars) (s : Slots) : Option (Option Job) := do
  let n ← word vars s t.size
  if n < t.minimum then return none
  if (← word vars s t.read) ≠ 0 then return none
  if (← word vars s t.written) ≠ 0 then return none
  let src ← getView vars s (.name t.source)
  if n ≠ src.len then return none
  let dst ← getView vars s (.name t.target) true
  if dst.len < n then return none
  return some ⟨src,dst,n⟩

def Plan.counters (t : Plan) (n : UInt64) (vars : Vars) (s : Slots) := do
  let s ← putWord vars s (.name t.read) n
  putWord vars s (.name t.written) n

structure Scratch where
  sample : Place
  element : Place
  deriving Repr, DecidableEq

def scratch? (t : Plan) (w : Worker) : Option Scratch := do
  let .branch _ l _ ← w.fetch t.fallback | none
  let .assign sample _ l ← w.fetch l | none
  let .byte _ transfer ← w.fetch l | none
  let .load element := transfer.action | none
  return ⟨sample,element⟩

/-- Fill private slots for the interpretation that counts the source
    traversal's steps. The suffix observes the counters and the heap. -/
def Scratch.complete (a : Scratch) (vars : Vars) (s : Slots) : Option UInt8 → Option Slots
  | none => some s
  | some b => do
    let s ← putWord vars s a.sample b.toUInt64
    putWord vars s a.element b.toUInt64

def Plan.finish (t : Plan) (job : Job) (w : Worker) (f : Frame) : Option Frame := do
  guard job.disjoint
  let payload ← job.copy f.heap
  let slots ← t.counters job.count w.vars f.slots
  let a ← scratch? t w
  return ⟨t.exit,← a.complete w.vars slots payload.last,payload.heap⟩

end Vive.C.Views.Copy
