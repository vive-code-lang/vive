-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Adapter.Landing

/-! Identify the next job in a task group's queue and the reservation
    it needs in the result arena. The ticket index names the position
    of the last live job in the original prefix. -/
namespace Vive.Core.Reference.Library.TaskGroup.Claim

def view (pool : Nat) := Value.reference (.opaque "destinations" pool)

structure Request where
  capacity : Nat
  jobs : Array Value
  pool : Nat
  memory : Memory
  policy : RunPolicy
  fits : jobs.size < 2^64

abbrev Cells := Array (Destination.Cell Value)

namespace Request

def count (r : Request) := r.jobs.size.toUInt64
def index (r : Request) := r.count - 1
def original (r : Request) := Value.buffer r.capacity r.jobs
def rest (r : Request) := Value.buffer r.capacity r.jobs.pop
def item (r : Request) := r.jobs.back?.getD (.word 0)
def arena (r : Request) := r.memory.arenas[r.pool]!
def reserved (r : Request) := Destination.claim? r.arena r.index.toNat
def store (r : Request) (v : Cells) := {r.memory with arenas := r.memory.arenas.insert r.pool v}
def more (r : Request) := decide (0 < r.jobs.size)
def ok (r : Request) := r.more && r.reserved.isSome
def args (r : Request) : Slots := #[some r.original,some (view r.pool),none,none]
def obtained (r : Request) : Slots := #[some r.rest,some (view r.pool),some r.item,word r.index]
def outputs (r : Request) := if r.ok then r.obtained else r.args
def final (r : Request) := if r.ok then r.store (r.reserved.getD #[]) else r.memory

variable {r : Request}

theorem index_toNat (h : r.more) : r.index.toNat = r.jobs.size - 1 := by
  have pos : 0 < r.jobs.size := of_decide_eq_true h
  rw [index,UInt64.toNat_sub_of_le]
  · simp [count,UInt64.toNat_ofNat_of_lt' r.fits]
  · simpa [count,UInt64.le_iff_toNat_le,UInt64.toNat_ofNat_of_lt' r.fits] using pos

theorem selected (h : r.more) : r.jobs[r.index.toNat]? = some r.item := by
  have pos : 0 < r.jobs.size := of_decide_eq_true h
  rw [index_toNat h]
  simp [item,Array.back?,show r.jobs.size - 1 < r.jobs.size by omega]

theorem selected_last (h : r.more) : r.jobs.back? = some r.item := by
  have pos : 0 < r.jobs.size := of_decide_eq_true h
  simp [item,Array.back?,show r.jobs.size - 1 < r.jobs.size by omega]

theorem precondition : r.ok ↔ r.more ∧ r.arena[r.jobs.size-1]? = some .vacant := by
  unfold ok
  rw [Bool.and_eq_true]
  by_cases h : r.more
  · rw [reserved,index_toNat h]
    unfold Destination.claim?
    split <;> simp_all
  · simp [h]

end Request

end Vive.Core.Reference.Library.TaskGroup.Claim
