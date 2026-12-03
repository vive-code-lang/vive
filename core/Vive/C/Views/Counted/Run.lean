-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Blocks

/-! Physical state of a scoped counted loop. The current lap, bound
    and cached value live across the interior labels. Only a transfer
    to the final label executes the increment and repeats the test. -/
namespace Vive.C.Views.Counted

structure Cursor where
  loop : Loop
  lap : UInt64
  laps : UInt64
  word : UInt64

def Loop.initial (t : Loop) (get : Scalar.Lookup) : Option UInt64 :=
  t.memo.elim (some 0) fun m => value get m.init

def Loop.open? (t : Loop) (get : Scalar.Lookup) : Option (Option Cursor) := do
  let laps ← value get t.gate.count
  if t.gate.takes laps then return some ⟨t,0,laps,← t.initial get⟩
  return none

def Cursor.advance (c : Cursor) := {c with lap := c.lap+1, word := c.word+c.loop.stride}

def Cursor.statement (c : Cursor) (loc : String) (b : Statement) : Statement :=
  if loc == c.loop.head && !(c.lap < c.laps) then .jump c.loop.exit
  else match b with
    | .jump l => .jump (if l == c.loop.next then c.loop.head else l)
    | .assign dst x l => .assign dst (if c.loop.cached x then constant c.word else x) l
    | op => op

def Cursor.follow (c : Cursor) (src dst : String) : Option Cursor :=
  if c.loop.has dst then some (if c.loop.tail src then c.advance else c) else none

def Cursor.step (c : Cursor) (vars : Vars) (f : Frame) (host : ByteIO.Host) : Option (Frame × Option Cursor) := do
  let raw ← c.loop.rows.lookup f.label
  let .running after ← (c.statement f.label raw).block.eval vars f.slots f.heap host | none
  return (after,c.follow f.label after.label)

end Vive.C.Views.Counted
