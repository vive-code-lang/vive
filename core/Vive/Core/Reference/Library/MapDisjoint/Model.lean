-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.MapScan.Model
import Vive.Core.Reference.Library.Sparse.Occupancy

/-! A batch records the original bucket of each hit in query order.
    A replacement store may have a different capacity. Only its
    occupied positions matter. -/
namespace Vive.Core.Reference.Library.MapDisjoint
open Sparse.Occupancy (total)

structure Ticket where
  pos : UInt64
  hash : UInt64
  key : Value

def Ticket.encode (t : Ticket) := Value.record [.word t.pos,.word t.hash,t.key]
def Ticket.pair (t : Ticket) (v : Value) := MapScan.Pair.mk t.hash t.key v

structure Batch where
  keys : Array (Option Ticket)
  values : Array (Option Value)
  cells : Array (Option Value)
  mask : UInt64

namespace Batch
variable (x : Batch)

def ticket (i : Nat) := x.keys[i]?.join
def replacement (i : Nat) := x.values[i]?.join
def available (i : Nat) := !(x.ticket i).isSome || (x.replacement i).isSome
def aligned := total x.keys == total x.values && (List.range x.keys.size).all x.available

structure Valid : Prop where
  keysFit : x.keys.size < UInt64.size
  valuesFit : x.values.size < UInt64.size
  vacancy : ∀ i t, x.ticket i = some t → x.cells[t.pos.toNat]? = some none
  distinct : ∀ i j t u, x.ticket i = some t → x.ticket j = some u → t.pos = u.pos → i = j

def install (i : Nat) (t : Ticket) (v : Value) : Batch :=
  {x with keys := x.keys.set! i none, values := x.values.set! i none,
          cells := x.cells.set! t.pos.toNat (some (t.pair v).bucket)}
def next (i : Nat) : Batch :=
  match x.ticket i, x.replacement i with
  | some t, some v => x.install i t v
  | _, _ => x
def refill (x : Batch) (i : Nat) : Nat → Batch
  | 0 => x
  | n+1 => (x.next i).refill (i+1) n

def tickets := Value.indexed (total x.keys) (x.keys.map (Option.map Ticket.encode))
def resultStore := Value.indexed (total x.values) x.values
def buckets := Value.indexed (total x.cells) x.cells
def mapOwner := Value.record [x.buckets,.word x.mask]
def held := Value.record [x.mapOwner,x.tickets,.word x.keys.size.toUInt64]
def args : Slots := #[some x.held,some x.resultStore,none]
def restored : Slots := #[none,none,some x.mapOwner]
def releaseKeys (m : Memory) : Memory := {m with held:=m.held-x.keys.size}
def released (m : Memory) : Memory := {m with held:=m.held-x.keys.size-x.values.size}
end Batch

structure Request where
  batch : Batch
  valid : batch.Valid
  policy : RunPolicy
  mem : Memory

def spec (r : Request) : Adapter.Call :=
  let x := r.batch
  let n := x.keys.size
  ⟨x.args,r.mem,r.policy,n,x.aligned,if x.aligned then (x.refill 0 n).restored else x.args,if x.aligned then x.released r.mem else r.mem⟩
end Vive.Core.Reference.Library.MapDisjoint
