-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Sync.Lock.Typed.Choices

/-! Track typed payloads while the shared mutex is unlocked or held. Every transfer is justified by the parsed shared provider. The two acquisitions see the latest released value, and the final root close requires the sole handle count to have reached zero. -/
namespace Vive.C.Sync.Lock.Typed

open Core.Reference (Value)

def valueCell (val : UInt64) (owner : Option Nat := none) (count : UInt64 := 1) : Shared.Cell Value :=
  ⟨count,owner,content (some val)⟩
def heldAt (base : Table) (k v : UInt64) (a : Option Nat := none) (count : UInt64 := 1) :=
  Shared.put base k (some (valueCell v a count))

@[simp] theorem lookup (t : Table) : Shared.put t k v k = v := by simp [Shared.put]
@[simp] theorem twice (t : Table) : Shared.put (Shared.put t k a) k b = Shared.put t k b := by
  funext i; by_cases h : k = i <;> simp [Shared.put,h,eq_comm]
@[simp] theorem restore {t : Table} (empty : t k = none) : Shared.put t k none = t := by
  funext i; by_cases h : i = k <;> simp [Shared.put,h,empty]

variable {h : Table} {key : UInt64} (lib : Shared.Checked text)
include lib

theorem refuse : Post text h actor h (.create v none) h := by
  intro opt input_
  obtain ⟨reg,denied⟩ := input_
  cases pick : opt.key with
  | none =>
    simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
      Shared.Code.eval,Shared.created,pick]
  | some k =>
    obtain ⟨vacant,pos⟩ := reg k pick
    have bad : opt.initialized = false := denied.resolve_left (by simp [pick])
    simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
      Shared.Code.eval,Shared.created,pick,bad,vacant,pos]

theorem make (fresh : h key = none) (pos : key ≠ 0) : Post text h actor h (.create v (some key)) (heldAt h key v) := by
  intro opt input_
  simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
    Shared.Code.eval,Shared.created,input_.1,input_.2,fresh,pos,heldAt,valueCell]

theorem lock (old : UInt64) : Post text h actor (heldAt h key old) (.lock key wait (some old))
    (heldAt h key old (some actor)) := by
  intro opt input_
  simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
    Shared.Code.eval,Shared.acquired,input_.1,input_.2,heldAt,valueCell]

theorem delayed (old : UInt64) : Post text h actor (heldAt h key old) (.lock key wait none) (heldAt h key old) := by
  intro opt input_
  change opt.denied = true at input_
  simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
    Shared.Code.eval,Shared.acquired,input_,heldAt,valueCell]

theorem unlock : Post text h actor (heldAt h key old (some actor)) (.unlock key val) (heldAt h key val) := by
  intro opt input_
  change opt.actor = actor at input_
  simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
    Shared.Code.eval,Shared.released,input_,heldAt,valueCell]

theorem relinquish (v : UInt64) : Post text h actor (heldAt h key v) (.release key) (heldAt h key v none 0) := by
  intro opt _
  simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
    Shared.Code.eval,Shared.updated,heldAt,valueCell]

theorem postponed (v : UInt64) : Post text h actor (heldAt h key v none 0) (.close key none) (heldAt h key v none 0) := by
  intro opt input_
  change opt.observed.getD 0 ≠ 0 at input_
  simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
    Shared.Code.eval,Shared.closed,input_,heldAt,valueCell]

theorem close (empty : h key = none) : Post text h actor (heldAt h key v none 0) (.close key (some v)) h := by
  intro opt input_
  change opt.observed.getD 0 = 0 at input_
  simp [lib.run,Packet.request,Packet.answer,Shared.allowed,Shared.Request.op,Shared.Op.expected,
    Shared.Code.eval,Shared.closed,input_,heldAt,valueCell,restore empty]

end Vive.C.Sync.Lock.Typed
