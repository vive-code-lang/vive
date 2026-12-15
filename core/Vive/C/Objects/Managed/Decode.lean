-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.MemberNames
import Vive.C.Objects.Managed.Values
import Vive.C.Objects.Managed.Worker

namespace Vive.C.Objects.Managed
open Vive.C.Storage (Ty Types)
open Service.Body (World)
open Service.Body.Objects (fieldValue)
namespace Worker

structure Snapshot where
  value : Contents
  allocations : List Nat

private def product (xs : List Snapshot) : Snapshot :=
  ⟨.product (Members.ofList (xs.map Snapshot.value)),xs.flatMap Snapshot.allocations⟩

private def array (next : Vive.C.Storage.Location → Option Snapshot) (ts : Types) (head : Vive.C.Storage.Location) (elem : Ty) (n : Nat) :
    Option (List Snapshot) :=
  let src := {head with ty := elem}
  (List.range n).mapM fun i => do next (← src.index ts i)

private def buffer (next : Vive.C.Storage.Location → Option Snapshot) (ts : Types) (w : World) (p : Vive.C.Storage.Location) : Option Snapshot := do
  let data ← (← fieldValue ts w p "data").asPointer
  let cap ← (← fieldValue ts w p "cap").asNat
  let len ← (← fieldValue ts w p "len").asNat
  if cap == 0 then
    guard (len == 0 && data.addr == Vive.C.Storage.Address.null)
    return ⟨.buffer 0 .nil,[]⟩
  let .elements id := data.addr.base | none
  let region ← w.regions[id]?.join
  let size ← ts.size region.elem
  guard (data.addr == Vive.C.Storage.Address.whole (.elements id) (cap*size))
  guard (len ≤ cap && region.count == cap && !region.flags)
  let xs ← array next ts data region.elem len
  return ⟨.buffer cap (Members.ofList (xs.map Snapshot.value)),id :: xs.flatMap Snapshot.allocations⟩

/-- Read the typed caller slot in the final physical heap.
    Arrays use the element type and count of the actual C member.
    Each nonempty buffer descriptor contributes its own allocation
    identity followed by the identities of initialized children. -/
def decode (ts : Types) (w : World) : Nat → Vive.C.Storage.Location → Option Snapshot
  | 0,_ => none
  | n+1,loc => do
    let next := decode ts w n
    if loc.ty == .named "vv_buffer" then return ← buffer next ts w loc
    match (← ts.layout loc.ty).form with
    | .number .u64 => return ⟨.word (← (← Service.Body.Objects.load ts w loc).asWord),[]⟩
    | .array elem count => return product (← array next ts loc elem count)
    | .record _ fields =>
      if let [{name := "data",ty := .array ..,..}] := fields then return ← next (← loc.member ts "data")
      let xs ← fields.zipIdx.mapM fun (field,i) => do
        guard (field.name == memberName i)
        next (← loc.member ts field.name)
      return product xs
    | _ => none

def observe (initial : Start) (raw : Final) (depth : Nat) : Option (Option Contents × List Nat) := do
  if raw.code = 0 then
    guard (raw.world.cells[0]?.join.isNone)
    return (none,[])
  guard (raw.code = 1)
  let item ← decode initial.types raw.world depth initial.out
  return (some item.value,item.allocations)

/-- Every region still live in the native element table occurs
    exactly once in the returned value. No word owner is retained. -/
def accounts (w : World) (ids : List Nat) :=
  ids.Nodup ∧ (∀ i ∈ ids, w.regions[i]?.join.isSome) ∧
    (∀ i ∈ List.range w.regions.size, w.regions[i]?.join.isSome → i ∈ ids) ∧ w.heap.all Option.isNone

instance : Decidable (accounts w ids) := by unfold accounts; infer_instance

structure Receipt (start_ : Start) (raw : Final) (depth : Nat) where
  output : Output
  ids : List Nat
  read : observe start_ raw depth = some (output.value,ids)
  coverage : accounts raw.world ids
  attempts : output.attempts = raw.attempts
  held : output.held = held raw.world
  credits : output.held = output.credits
  status : raw.code = if output.value.isSome then 1 else 0

def receive (initial : Start) (depth : Nat) (raw : Final) : Option (Receipt initial raw depth) :=
  match hit : observe initial raw depth with
  | none => none
  | some (x,ids) =>
    let out : Output := ⟨x,raw.attempts,held raw.world⟩
    if h : accounts raw.world ids ∧ out.held = out.credits ∧ raw.code = (if x.isSome then 1 else 0) then
      some ⟨out,ids,hit,h.1,rfl,rfl,h.2.1,h.2.2⟩
    else none

def program (defs : Service.Body.Definitions) (init : Start) (fuel : Nat) : Tree Output :=
  (tree defs init fuel).observe fun raw => (receive init fuel raw).map Receipt.output

theorem reported (ok : (program defs init fuel).pick permit = some out) :
    ∃ final, run defs init permit fuel = some final ∧ ∃ receipt : Receipt init final fuel, receipt.output = out := by
  rw [program,Tree.pick_observe,attempts] at ok
  obtain ⟨x,ran,hit⟩ := Option.bind_eq_some.mp ok
  obtain ⟨receipt,_,eq⟩ := Option.map_eq_some'.mp hit
  exact ⟨x,ran,receipt,eq⟩

end Worker

end Vive.C.Objects.Managed
