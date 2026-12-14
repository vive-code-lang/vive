-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Collection.Ring.Request
import Vive.Core.Reference.Library.WordDeque.RingAdvance

/-! Read and write are logical offsets from the original head. Their
    difference counts vacancies between the retained prefix and the
    unvisited originals. A pending visit owns one of those vacancies. -/
namespace ViveProofs.Libraries.Authored.DequeFilter
open Vive.Core Reference Library Collection

structure Scan extends Ring.Request where
  cells : Array (Option Value)
  kept : Array Value
  seen : Nat

namespace Scan
def initial (r : Ring.Request) : Scan := ⟨r,r.ring.cells,#[],0⟩
variable (s : Scan)
abbrev written := s.kept.size
abbrev left := s.ring.len-s.seen
abbrev count := s.written+s.left
abbrev active := s.seen < s.ring.len
abbrev gap := s.written < s.seen
abbrev src := s.ring.bucket s.seen
abbrev dst := s.ring.bucket s.written
abbrev item := s.ring.at_ s.seen
def original (i) := if i<s.seen then s.kept[i]? else some (s.ring.at_ i)
def survivors (i) := if i<s.written then s.kept[i]? else some (s.ring.at_ (i+(s.seen-s.written)))
def result : Ring.Data := ⟨s.cells,s.ring.head,s.count⟩
def take := {s with cells:=s.cells.set! s.src none,seen:=s.seen+1}
def put (x : Value) := {s with cells:=s.cells.set! s.dst (some x),kept:=s.kept.push x}
def keep := s.take.put s.item

structure Valid : Prop where
  capacity : s.cells.size=s.ring.cap
  order : s.written≤s.seen
  bound : s.seen≤s.ring.len
  count : Store.count s.cells=s.count
  view : ∀ i<s.ring.len, s.cells[s.ring.bucket i]?=some (s.original i)

theorem begin_ (r) : (initial r).Valid := by
  refine ⟨rfl,Nat.le_refl _,Nat.zero_le _,?_,fun i h => ?_⟩
  · simpa [count,written,left,initial] using r.valid.count
  · simpa [original,initial] using r.valid.cell h

variable {s} (v : s.Valid)
include v
theorem Valid.live (a : s.active) : s.cells[s.src]?=some (some s.item) := by
  simpa [original] using v.view _ a
theorem Valid.vacant (h : s.gap) : s.cells[s.dst]?=some none := by
  have i : s.written < s.ring.len := Nat.lt_of_lt_of_le h v.bound
  simpa [original,show s.kept.size<s.seen from h,written] using v.view _ i
theorem Valid.moving (a : s.active) : s.src≠s.dst ↔ s.gap := by
  have b := v.order
  have eq := s.valid.injective a (Nat.lt_of_le_of_lt b a)
  unfold src dst gap
  constructor
  · intro h; have ne : s.seen≠s.written := fun same => h (congrArg s.ring.bucket same)
    omega
  · intro h same; have := eq same; omega
theorem Valid.limit : s.count≤s.ring.len := by
  have := v.order; have := v.bound; unfold Scan.count left; omega

omit v in
theorem follows (r : Ring.Request) (a : i<r.ring.len) :
    Cycle.next r.ring.cap (r.ring.bucket i)=r.ring.bucket (i+1) :=
  WordDeque.RingAdvance.follows (r.valid.headed a) (Nat.lt_of_lt_of_le a r.valid.length)
omit v in
theorem bounded (r : Ring.Request) (a : i≤r.ring.len) : r.ring.bucket i<2^64 := by
  have h := r.valid.head_le
  have l := r.valid.length
  have n := r.valid.fits.1
  unfold Ring.Data.bucket Cycle.after; split <;> omega

end Scan
end ViveProofs.Libraries.Authored.DequeFilter
