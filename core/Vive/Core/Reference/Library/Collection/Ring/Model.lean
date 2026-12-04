-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Cloning.Builder
import Vive.Core.Reference.Library.Cycle
import Vive.Core.Reference.Library.Sparse.Occupancy

/-! A deque occupies one circuit of its sparse backing.
    Its logical sequence starts at the head, crosses the
    physical end at most once and ends after the live count. -/
namespace Vive.Core.Reference.Library.Collection

namespace Ring

structure Data where
  cells : Array (Option Value)
  head : Nat
  len : Nat
namespace Data
variable (r : Data)
abbrev cap := r.cells.size
def first := min r.len (r.cap-r.head)
def second := r.len-r.first
def bucket := Cycle.after r.cap r.head
def get (i : Nat) := (r.cells[r.bucket i]?).join
def at_ (i : Nat) := (r.get i).getD default
def storage := Value.indexed r.len r.cells
def value := Value.record [r.storage,.word r.head.toUInt64]
def changed (i : Nat) (x : Value) := {r with cells:=r.cells.set! (r.bucket i) (some x)}
def remove (i : Nat) := {r with cells:=r.cells.set! (r.bucket i) none,len:=r.len-1}
def entry (i : Nat) := Value.record [(r.remove i).value,.word (r.bucket i).toUInt64]
structure Valid : Prop where
  limit : r.cap≤2^63
  head : r.head<r.cap ∨ r.head=0
  length : r.len≤r.cap
  count : Store.count r.cells=r.len
  live : ∀ i,i<r.len → r.get i=some (r.at_ i)
variable {r} (v : r.Valid)
include v
theorem Valid.fits : r.cap<2^64 ∧ r.head<2^64 ∧ r.len<2^64 := by have := v.limit;have := v.length;rcases v.head with a|a <;> omega
theorem Valid.sum (e : i<r.len) : r.head+i<2^64 := by have := v.limit;have := v.length;rcases v.head with a|a <;> omega
theorem Valid.headed (e : i<r.len) : r.head<r.cap := by have := v.length;rcases v.head with a|a <;> omega
theorem Valid.inside (e : i<r.len) : r.bucket i<r.cap := Cycle.after_lt (v.headed e) (Nat.lt_of_lt_of_le e v.length)
theorem Valid.injective (a : i<r.len) (b : j<r.len) (h : r.bucket i=r.bucket j) : i=j := by
  have obj := congrArg (Cycle.distance r.cap r.head) h
  simp only [bucket,Cycle.distance_after (v.headed a) (Nat.lt_of_lt_of_le a v.length),
    Cycle.distance_after (v.headed b) (Nat.lt_of_lt_of_le b v.length)] at obj
  exact obj
theorem Valid.cell (a : i<r.len) : r.cells[r.bucket i]?=some (some (r.at_ i)) := Option.join_eq_some.mp (v.live i a)
theorem Valid.filled (a : i<r.len) (b : j<r.len) (x : Value) :
    (r.changed i x).get j=if i=j then some x else r.get j := by
  have cap : (r.changed i x).cap=r.cap := by simp [cap,changed]
  have index : (r.changed i x).bucket j=r.bucket j := by unfold bucket;rw [cap];rfl
  rw [get,index];by_cases eq : i=j
  · subst j;simp [changed,Array.set!_eq_setIfInBounds,show r.bucket i<r.cells.size from v.inside a]
  · have ne := mt (v.injective a b) eq
    simp [changed,Array.set!_eq_setIfInBounds,ne,eq,get]
theorem Valid.updated (a : i<r.len) (b : j<r.len) (x : Value) :
    (r.changed i x).at_ j=if i=j then x else r.at_ j := by
  unfold at_;rw [v.filled a b];split <;> rfl
theorem Valid.head_le : r.head≤r.cap := by rcases v.head with a|a <;> omega
theorem Valid.front (i : Nat) (h : i<r.first) : r.bucket i=r.head+i := by
  have := v.head_le;unfold first at h;unfold bucket Cycle.after;rw [if_pos (by omega)]
theorem Valid.back (i : Nat) (h : i<r.second) : r.bucket (r.first+i)=i := by
  have := v.head_le;unfold second first at h;unfold first bucket Cycle.after;split <;> omega
end Data

end Ring

end Vive.Core.Reference.Library.Collection
