-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.BytePool.Append.State

namespace Vive.Core.Reference.Library.BytePool.Append
open Machine Adapter

private def primitive (b : Bool) (op : Op) (s : Frame) (m : Nat) :
    Option (Adapter.Effect (world b) op s m) :=
  match op with
  | .len d i =>
    if h : s.object? i=some (.atom .query) then
      some ⟨true,s.set! d (.word (.ref .len)),m,fun x => by
        have hold : liveAt ((world b x).slots s) i=.ok (.byteView x.val.r.view) := (world b x).held h
        dsimp only; simp only [runOp,readLength,hold,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else if h : s.object? i=some (.atom .room) then
      some ⟨true,s.set! d (.word (.ref .start)),m,fun x => by
        have hold : liveAt ((world b x).slots s) i=.ok x.val.reserve.result.data := (world b x).held h
        have len : readLength ((world b x).slots s) i=.ok x.val.pool.bytes.size := by
          rw [readLength,hold];change Except.ok (x.val.pool.bytes.map Value.octet).size=_
          rw [Array.size_map]
        dsimp only; simp only [runOp,len,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | .put i j =>
    if h : b=true ∧ s.object? i=some (.atom .more) ∧ s.object? j=some row then
      some ⟨true,(s.set! j .vacant).set! i (atom .added),m,fun x => by
        let cells := x.val.pool.entries.map Entry.record
        have held : liveAt ((world b x).slots s) i=.ok (.buffer x.val.reserve.result.rowCap cells) := (world b x).held h.2.1
        have value : liveAt ((world b x).slots s) j=.ok x.val.row.record := (world b x).held h.2.2
        have room : ¬cells.size ≥ x.val.reserve.result.rowCap := by
          rw [show cells.size=x.val.pool.entries.size from Array.size_map]
          exact Nat.not_le_of_lt (x.val.room (x.property.trans h.1)).1
        have eq : cells.push x.val.row.record=x.val.inserted.entries.map Entry.record := Array.map_push.symm
        dsimp only; simp only [runOp,readBuffer,held,value,if_neg room,eq,Env.put,bind,Except.bind,pure,Except.pure];rfl⟩
    else none
  | op => structured? (env b) op s m

def paths [DecidableEq Instr] (p : Checked) : Cases Input.spec Bool Mark Part p :=
  ⟨[false,true],by decide,Input.ok,world,pattern,meaning,fun b => {primitive:=primitive b,worker:=worker? b p}⟩

def certify? [DecidableEq Instr] (p : Checked) (q : CheckedProc) := (paths p).certify? q

end Vive.Core.Reference.Library.BytePool.Append
