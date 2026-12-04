-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Rearrange.Rotate
import Vive.Core.Reference.Library.VectorInto.Model

/-! A drain retains the capacity and the residents outside a selected interval.
Only the residents from that interval are available to its consumers. -/
namespace Vive.Core.Reference.Library.VectorDrain
open VectorInto (Cursor Request Sized iterator visit)
open Rearrange (Input between)

def outside (x : Input) := x.xs.take x.first.toNat ++ x.xs.drop x.stop.toNat
def selected (x : Input) := between x.xs x.first.toNat x.stop.toNat
def cursor (x : Input) : Cursor := ⟨(outside x).toArray,0,selected x⟩
def drain (cap : Nat) (c : Cursor) : Value := .record [iterator cap c]
def pair (cap : Nat) (c : Cursor) (result : Option Value := none) : Slots := #[some (drain cap c),result]

def begin_ (x : Input) : Adapter.Call :=
  let i := word x.first
  let j := word x.stop
  let args := #[some (.buffer x.cap x.xs.toArray),i,j,none]
  let out := #[none,i,j,some (drain x.cap (cursor x))]
  ⟨args,x.mem,x.policy,x.xs.length-x.first.toNat,decide x.valid,if x.valid then out else args,x.mem⟩

def pop (back : Bool) (r : Request) : Adapter.Call :=
  let (end_,item) := visit back r.value
  ⟨pair r.cap r.value,r.mem,r.policy,0,item.isSome,pair r.cap end_ item,r.mem⟩

def borrowed (r : Request) : Option Value := some (.reference (drain r.cap r.value))

def length (r : Request) : Adapter.Call :=
  ⟨#[borrowed r,none],r.mem,r.policy,0,true,#[borrowed r,word r.value.pending.size.toUInt64],r.mem⟩

def slice (x : Sized) : Adapter.Call :=
  let r := x.val
  ⟨#[borrowed r,none],r.mem,r.policy,0,true,#[borrowed r,some (.slice r.value.unread.toArray 0 r.value.unread.length)],r.mem⟩

def restored (cap : Nat) (kept : Array Value) : Slots := #[none,some (.buffer cap kept)]

def finish (x : Sized) : Adapter.Call :=
  let r := x.val
  let args := pair r.cap r.value
  let empty := r.value.pending.size == 0
  ⟨args,r.mem,r.policy,0,empty,if empty then restored r.cap r.value.kept else args,r.mem⟩

def discard (m : Memory) (xs : List Value) := xs.foldl (fun acc v => Reference.release v acc) m

def close (r : Request) : Adapter.Call :=
  ⟨pair r.cap r.value,r.mem,r.policy,r.value.unread.length,true,restored r.cap r.value.kept,discard r.mem r.value.unread⟩

end Vive.Core.Reference.Library.VectorDrain
