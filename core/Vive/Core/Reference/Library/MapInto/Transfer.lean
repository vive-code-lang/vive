-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Cursor
import Vive.Core.Reference.Library.MapInto.Step
import Vive.Core.Reference.Library.WordMap.Placement

/-! The first transfer clears one bucket. A projection releases the
    companion, and empty drain recovery keeps the allocation. -/
namespace Vive.Core.Reference.Library.MapInto
open Adapter

def Cursor.after (x : Cursor) := if h : x.hit.isSome then x.take h else x
def Cursor.token (x : Cursor) := cursor x.t.row x.start

def transfer (x : Cursor) : Call :=
  ⟨input x.t.row x.start, x.mem,x.policy,0,x.hit.isSome,
   #[some x.after.token,x.hit.map MapScan.Pair.key,x.hit.map MapScan.Pair.value],x.mem⟩

theorem Kernel.transfer (c : Kernel q) (x : Cursor) : (transfer x).runs p q budget := by
  have live : x.hit.isSome = decide (x.t.len≠0) := by rw [x.count];exact x.present
  unfold Call.runs MapInto.transfer
  cases e : x.hit with
  | none =>
    have empty : x.t.len=0 := by rw [e] at live;simpa using live.symm
    simp only [Cursor.after,e,Option.isSome_none,Bool.false_eq_true,↓reduceDIte,Cursor.token,MapScan.Table.row,empty]
    exact (c.empty).extend (by decide)
  | some pair =>
    have h : x.hit.isSome := by rw [e];rfl
    have nz : x.t.len≠0 := of_decide_eq_true (live.symm.trans h)
    have count : x.t.len<UInt64.size := x.count.symm ▸ x.left_fit
    have size : x.t.cells.size=x.t.width := Array.size_map ..
    have fit : x.t.cells.size<UInt64.size := size.symm ▸ x.t.fits
    have found : IndexedBuffer.findOccupied x.t.cells x.start.toNat x.t.cells.size=x.pos := by rw [size];rfl
    have at_ : x.t.cells[x.pos]?.join = some pair.bucket := by
      rw [x.t.at,show x.t.item x.pos=some pair from e];rfl
    have next : (x.take h).start=(x.pos+1).toUInt64 := by
      change x.stop.toUInt64=_
      simp [MapScan.Request.stop,h]
    simp only [Cursor.after,dif_pos h,Cursor.token,next,Cursor.row]
    exact c.yields nz count fit found at_

def transfer? [DecidableEq Instr] (p : Checked) (q : CheckedProc) : Option (Implementation transfer p q) := do
  let k ← kernel? q
  return ⟨⟨budget,0⟩,k.down.transfer⟩

inductive Query where
  | mapLen | capacity | isEmpty | releaseMap | dropMap
  | start | wrap | len | wrappedLen | next | wrappedNext | empty | wrappedEmpty | finish | pairs | key | value
  deriving DecidableEq

def Cursor.release (x : Cursor) := {x.mem with held:=x.mem.held-x.t.width}
def Cursor.pair (x : Cursor) := x.hit.getD ⟨0,.word 0,.word 0⟩
def Cursor.wrapped (x : Cursor) := Value.record [x.token]

def spec (kind : Query) (x : Cursor) : Call :=
  let give (args result : Slots) (ok : Bool) (m : Memory) : Call :=
    ⟨args,x.mem,x.policy,0,ok,result,m⟩
  let start (v : Value) := give #[some x.t.owner,none] #[none,some v] true x.mem
  let read (v : Value) (n : UInt64) := give #[some v.reference,none] #[some v.reference,word n] true x.mem
  let len (v : Value) := read v x.t.len.toUInt64
  let empty (v : Value) :=
    let a := #[some v]
    if x.hit.isSome then give a a false x.mem else give a #[none] true x.release
  let take (keep drop : Value) :=
    let a := #[some x.wrapped,none]
    if x.hit.isSome then give a #[some x.after.wrapped,some keep] true (Reference.release drop x.mem)
    else give a a false x.mem
  let init := Cursor.fresh x.t x.policy x.mem
  match kind with
  | .mapLen => len x.t.owner
  | .capacity => read x.t.owner (WordMap.room x.t.width).toUInt64
  | .isEmpty => read x.t.owner (if x.t.len=0 then 1 else 0)
  | .releaseMap => empty x.t.owner
  | .dropMap => give #[some x.t.owner] #[none] true (Reference.release x.t.owner x.mem)
  | .start => start init.token
  | .wrap => start init.wrapped
  | .len => len x.token
  | .wrappedLen => len x.wrapped
  | .next => transfer x
  | .wrappedNext => give #[some x.wrapped,none,none]
      #[some x.after.wrapped,x.hit.map MapScan.Pair.key,x.hit.map MapScan.Pair.value] x.hit.isSome x.mem
  | .empty => empty x.token
  | .wrappedEmpty => empty x.wrapped
  | .finish =>
    let a := #[some x.wrapped,none]
    if x.hit.isSome then give a a false x.mem
    else give a #[none,some (.record [x.t.row,.word (x.t.width.toUInt64-1)])] true x.mem
  | .pairs => give #[some x.wrapped,none] #[none,some x.token] true x.mem
  | .key => take x.pair.key x.pair.value
  | .value => take x.pair.value x.pair.key

end Vive.Core.Reference.Library.MapInto
