-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Model

namespace ViveProofs.Libraries.Authored.DequeFilter.Scan
open Vive.Core Reference Library Collection

@[simp] theorem put_size (s : Scan) (x) : (s.put x).written = s.written+1 := Array.size_push ..
variable {s : Scan} (v : s.Valid)
include v

private theorem Valid.edit (a : i<s.ring.len) (b : j<s.ring.len) (item : Option Value) :
    (s.cells.set! (s.ring.bucket i) item)[s.ring.bucket j]? =
      some (if i=j then item else s.original j) := by
  have low : s.ring.bucket i < s.cells.size := by rw [v.capacity]; exact s.valid.inside a
  by_cases same : i=j
  · subst j; simp [Array.set!_eq_setIfInBounds,low]
  · have ne := mt (s.valid.injective a b) same
    simp [Array.set!_eq_setIfInBounds,ne,same,v.view _ b]

theorem Valid.take (a : s.active) : s.take.Valid := by
  have ord := v.order
  refine ⟨by simp [Scan.take,v.capacity],Nat.le_succ_of_le ord,a,?_,fun i h => ?_⟩
  · have update : Store.count s.take.cells+1=Store.count s.cells := Sparse.Occupancy.remove (v.live a)
    rw [v.count] at update
    change Store.count s.take.cells = s.written+(s.ring.len-(s.seen+1))
    unfold Scan.count left active at *; omega
  · change (s.cells.set! (s.ring.bucket s.seen) none)[s.ring.bucket i]? =
      some (if i<s.seen+1 then s.kept[i]? else some (s.ring.at_ i))
    rw [v.edit a h]
    by_cases same : s.seen=i
    · subst i; simp [Array.getElem?_eq_none ord]
    · simp only [if_neg same,original,show (i<s.seen+1)=(i<s.seen) from propext (by omega)]

theorem Valid.put (g : s.gap) (x) : (s.put x).Valid := by
  have inside : s.written<s.ring.len := Nat.lt_of_lt_of_le g v.bound
  refine ⟨by simp [Scan.put,v.capacity],by rw [put_size];exact g,v.bound,?_,fun i h => ?_⟩
  · have update : Store.count (s.put x).cells=Store.count s.cells+1 := Sparse.Occupancy.add (v.vacant g) x
    rw [update,v.count]; unfold Scan.count; rw [put_size]
    change s.written+s.left+1=s.written+1+s.left; omega
  · change (s.cells.set! (s.ring.bucket s.written) (some x))[s.ring.bucket i]? =
      some (if i<s.seen then (s.kept.push x)[i]? else some (s.ring.at_ i))
    rw [v.edit inside h,Array.getElem?_push]
    by_cases same : s.written=i
    · subst i; simp [written,show s.kept.size<s.seen from g]
    · simp [original,show s.kept.size≠i from same,show i≠s.kept.size from Ne.symm same,written]

theorem Valid.pending : s.take.gap := Nat.lt_succ_of_le v.order
theorem Valid.keep (a : s.active) : s.keep.Valid := (v.take a).put v.pending _
theorem Valid.same (a : s.active) (eq : s.src=s.dst) : s.keep.cells = s.cells := by
  change (s.cells.set! s.src none).set! s.dst (some s.item)=_
  rw [←eq]
  have restore : s.cells.set! s.src (some s.item)=s.cells := Sparse.Occupancy.self (v.live a)
  simpa [Array.set!_eq_setIfInBounds] using restore

end ViveProofs.Libraries.Authored.DequeFilter.Scan
