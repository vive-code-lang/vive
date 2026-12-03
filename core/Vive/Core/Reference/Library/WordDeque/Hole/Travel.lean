-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Hole.Ends
import Vive.Core.Reference.Library.WordDeque.Arithmetic
import Vive.Core.Reference.Library.WordDeque.Scalar
import Vive.Core.Reference.Library.Adapter.Flow.Reader

/-! Travel the vacancy between two logical positions. The stride is
    one to move forward and capacity minus one to move backward.
    The remaining distance bounds the number of moves. -/
namespace Vive.Core.Reference.Library.WordDeque

namespace Hole
open Adapter

structure Trip where
  r : Request
  spare : r.deq.len < r.deq.cap
  first : Nat
  stop : Nat
  src : first ≤ r.deq.len
  dst : stop ≤ r.deq.len
  forward : Bool
  ordered : if forward then first ≤ stop else stop ≤ first

namespace Trip
abbrev v (x : Trip) := x.r.deq
def offset (x : Trip) := x.v.pos x.first
def count (x : Trip) := if x.forward then x.stop-x.first else x.first-x.stop
def stride (x : Trip) := if x.forward then 1 else x.v.cap-1
def neighbor (x : Trip) := if x.forward then x.first+1 else x.first-1
def index (x : Trip) := x.v.pos x.neighbor
def active (x : Trip) := decide (x.count ≠ 0)

theorem offset_lt (x : Trip) : x.offset < x.v.cap := x.r.valid.position (Nat.lt_of_le_of_lt x.src x.spare)
theorem fit (x : Trip) : x.count < 2^64 := by
  have := x.r.valid.length
  have a := x.src
  have b := x.dst
  unfold count; split <;> omega
theorem stopped (x : Trip) (z : x.count = 0) : x.first = x.stop := by
  have dir := x.ordered
  unfold count at z
  split at z <;> simp_all <;> omega

theorem toward (x : Trip) (more : x.count ≠ 0) :
    (if x.forward then x.neighbor ≤ x.stop else x.stop ≤ x.neighbor) ∧
    x.neighbor ≤ x.v.len ∧ adjacent x.first x.neighbor := by
  have a : x.first ≤ x.v.len := x.src
  have b : x.stop ≤ x.v.len := x.dst
  unfold count neighbor adjacent at *
  split <;> simp_all <;> omega

def next (x : Trip) (more : x.count ≠ 0) : Trip :=
  {x with first := x.neighbor,src := (x.toward more).2.1,ordered := (x.toward more).1}
theorem decrements (x : Trip) (h : x.count ≠ 0) : (x.next h).count = x.count-1 := by
  unfold next neighbor count
  split <;> simp_all <;> omega

theorem location (x : Trip) (more : x.count ≠ 0) :
    Cycle.after x.v.cap x.offset x.stride = x.index := by
  have le := x.toward more
  have orig : x.first < x.v.cap := Nat.lt_of_le_of_lt x.src x.spare
  have other : x.neighbor < x.v.cap := Nat.lt_of_le_of_lt le.2.1 x.spare
  have valid : x.v.Valid := x.r.valid
  have head := valid.inside (show 0 < x.v.cap by omega)
  change Cycle.after x.v.cap (x.v.pos x.first) x.stride = x.v.pos x.neighbor
  by_cases h : x.forward
  · simp only [stride,neighbor,h,↓reduceIte] at other ⊢
    exact valid.plus other
  · have nz : x.first > 0 := by simp [count,h] at more; omega
    rw [stride,if_neg h,neighbor,if_neg h]
    unfold Ring.pos Cycle.after
    split <;> split <;> split <;> omega

theorem wrap (x : Trip) (more : x.count ≠ 0) :
    DequeRead.wrapped (x.offset+x.stride).toUInt64 x.v.cap.toUInt64 = x.index.toUInt64 := by
  have old := x.offset_lt
  have fit : x.v.cap ≤ 2^63 := x.r.valid.fits
  have bound : x.offset+x.stride < 2^64 := by unfold stride; split <;> omega
  rw [wrapped bound (show x.v.cap < 2^64 by omega),x.location more]

def frame (x : Trip) (i count : Nat) :=
  #[some (x.v.hole i).storage,word (x.v.pos i).toUInt64,word x.stride.toUInt64,word count.toUInt64,word x.v.cap.toUInt64]
def args (x : Trip) := x.frame x.first x.count
def output (x : Trip) := x.frame x.stop 0
end Trip

end Hole

end Vive.Core.Reference.Library.WordDeque
