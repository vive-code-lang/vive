-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Authored.DequeFilter.Gap

/-! Early close preserves the entire unvisited suffix. Once a gap
    opens, moving an original keeps the width of the gap constant. -/
namespace ViveProofs.Libraries.Authored.DequeFilter.Scan
open Vive.Core Reference Library Collection
variable (s : Scan)
@[simp] theorem keep_written : s.keep.written=s.written+1 := put_size ..
theorem shorter (a : s.active) : s.keep.left+1=s.left := by
  change s.ring.len-(s.seen+1)+1=s.ring.len-s.seen; unfold active at a; omega
theorem keeps_count (a : s.active) : s.keep.count=s.count := by
  unfold count; rw [keep_written,←s.shorter a]; omega
theorem keeps_gap (g : s.gap) : s.keep.gap := by
  unfold gap; rw [keep_written]; exact Nat.succ_lt_succ g
def finish (s : Scan) : Ring.Data :=
  if _h : s.active ∧ s.gap then s.keep.finish else s.result
termination_by s.left
decreasing_by have := s.shorter _h.1; omega

structure Recovered (r : Ring.Data) : Prop where
  valid : r.Valid
  cap : r.cap=s.ring.cap
  head : r.head=s.ring.head
  len : r.len=s.count
  items : ∀ i<s.count, r.get i=s.survivors i

variable {s} (v : s.Valid)
include v
private theorem Valid.join (h : ¬(s.active ∧ s.gap)) (i : Nat) (b : i<s.count) :
    s.original i=s.survivors i := by
  have l := v.order
  have n := v.bound
  unfold active gap at h
  unfold Scan.count left at b
  unfold original survivors
  by_cases low : i<s.written
  · rw [if_pos low,if_pos (by omega)]
  · have eq : s.seen=s.written := by omega
    simp [eq]
theorem Valid.done (h : ¬(s.active ∧ s.gap)) : s.Recovered s.result := by
  have cap : s.result.cap=s.ring.cap := v.capacity
  have seq (i) (low : i<s.count) : s.result.get i=s.survivors i := by
    have bucket : s.result.bucket i=s.ring.bucket i := by unfold Ring.Data.bucket; rw [cap]; rfl
    rw [Ring.Data.get,bucket]; change (s.cells[s.ring.bucket i]?).join=_
    rw [v.view _ (Nat.lt_of_lt_of_le low v.limit),v.join h _ low]; rfl
  refine ⟨⟨by rw [cap];exact s.valid.limit,by rw [cap];exact s.valid.head,
    by rw [cap];exact Nat.le_trans v.limit s.valid.length,v.count,?_⟩,cap,rfl,rfl,seq⟩
  intro i low
  unfold Ring.Data.at_
  rw [seq i low]
  unfold survivors
  split
  · rename_i yes; rw [Array.getElem?_eq_getElem yes]; rfl
  · rfl

theorem Valid.survivor (i) : s.keep.survivors i=s.survivors i := by
  have ord := v.order
  unfold survivors; rw [keep_written]
  change (if i<s.written+1 then (s.kept.push s.item)[i]? else
    some (s.ring.at_ (i+(s.seen+1-(s.written+1)))))=_
  rw [Array.getElem?_push]
  by_cases eq : i=s.written
  · subst i; simp [written,show s.kept.size+(s.seen-s.kept.size)=s.seen by unfold written at ord;omega]
  · rw [if_neg (show i≠s.kept.size from eq)]
    rw [show s.seen+1-(s.written+1)=s.seen-s.written by omega]
    simp only [show (i<s.written+1)=(i<s.written) from propext (by omega)]

omit v in
theorem Valid.finish {s : Scan} (v : s.Valid) : s.Recovered s.finish := by
  rw [Scan.finish]; split
  · rename_i h
    have rest := (v.keep h.1).finish
    have cnt := s.keeps_count h.1
    exact ⟨rest.valid,rest.cap,rest.head,rest.len.trans cnt,
      fun i low => (rest.items i (by rwa [cnt])).trans (v.survivor i)⟩
  · exact v.done ‹_›
termination_by s.left
decreasing_by have := s.shorter (show s.active ∧ s.gap from by assumption).1; omega

end ViveProofs.Libraries.Authored.DequeFilter.Scan
