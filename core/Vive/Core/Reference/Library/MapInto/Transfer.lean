-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapInto.Cursor
import Vive.Core.Reference.Library.WordMap.Placement

/-! The first transfer clears one bucket. A projection releases the
    companion, and empty drain recovery keeps the allocation. -/
namespace Vive.Core.Reference.Library.MapInto
open Adapter

def cursor (row : Value) (pos : UInt64) : Value := .record [row,.word pos]
def input (row : Value) (pos : UInt64) : Slots := #[some (cursor row pos),none,none]

def Cursor.after (x : Cursor) := if h : x.hit.isSome then x.take h else x
def Cursor.token (x : Cursor) := cursor x.t.row x.start

def transfer (x : Cursor) : Call :=
  ⟨input x.t.row x.start, x.mem,x.policy,0,x.hit.isSome,
   #[some x.after.token,x.hit.map MapScan.Pair.key,x.hit.map MapScan.Pair.value],x.mem⟩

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
