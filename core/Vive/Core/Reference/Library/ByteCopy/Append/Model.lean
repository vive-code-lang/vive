-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.ByteCopy.Model
import Vive.Core.Reference.Library.Collection.Capacity.Model

namespace Vive.Core.Reference.Library.ByteCopy.Append
structure Request extends ByteCopy.Request where
  dst : Collection.Capacity.State
  valid : dst.valid .vector

namespace Request
variable (r : Request)
abbrev cap := r.dst.cap
abbrev live := r.dst.items
abbrev n := r.view.length
def reserve : Collection.Capacity.Request .vector := ⟨r.dst,r.valid,r.n.toUInt64,r.policy,r.mem⟩
def fits := decide (r.live.size+r.n ≤ r.cap)
def room (reserved : Bool) := if reserved then Collection.Capacity.retained r.reserve r.fits
  else Collection.Capacity.result r.reserve (.reserve false)
def byte := Bytes.byte r.mem r.view
def items (i : Nat) := r.live ++ pack r.byte i
def args (limit : Nat) (xs : Array Value) : Slots := #[some (.buffer limit xs),Bytes.view r.view]
def spec (reserved : Bool) : Adapter.Call :=
  let grant := r.room reserved
  ⟨r.args r.cap r.live,r.mem,r.policy,if grant.ok then r.n else 0,grant.ok,
    r.args grant.cap (if grant.ok then r.items r.n else r.live),grant.mem⟩

theorem bound : r.live.size ≤ r.cap ∧ r.cap < 2^64 := by
  have ⟨lo,hi⟩ := r.valid
  change r.cap ≤ 2^64 - 1 at hi
  exact ⟨lo,by omega⟩

theorem granted (h : (r.room reserved).ok) : r.live.size+r.n ≤ (r.room reserved).cap := by
  cases reserved
  · have selected := (Collection.Capacity.granted r.reserve h).1
    have need := Collection.Capacity.enough r.reserve false
    change r.live.size + r.n.toUInt64.toNat ≤ _ at need
    rw [←selected,UInt64.toNat_ofNat_of_lt' r.sized] at need
    exact need
  · exact of_decide_eq_true h
theorem regions (reserved) : (r.room reserved).mem.regions = r.mem.regions := by
  cases reserved
  · simp only [room,Bool.false_eq_true,↓reduceIte,Collection.Capacity.result]
    split
    · unfold Collection.Capacity.acquire Reference.request
      dsimp only
      repeat' split
      all_goals rfl
    · rfl
  · rfl
@[simp] theorem empty : r.items 0 = r.live := by simp [items,pack]
theorem next (i) : r.items (i+1) = (r.items i).push (.octet (r.byte i)) := by
  rw [items,advance,Array.append_push,items]
end Request
end Vive.Core.Reference.Library.ByteCopy.Append
