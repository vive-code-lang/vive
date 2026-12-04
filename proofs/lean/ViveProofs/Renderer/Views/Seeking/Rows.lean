-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Seeking.State
import ViveProofs.Renderer.Views.Counted.State
import ViveProofs.Renderer.Motion.Facts

/-! Reconstruct the loop condition, byte load, predicate
    decisions, and increment for one skipped byte. -/
namespace ViveProofs.Renderer.Views.Seeking
open Vive C.Views C.Views.Seeking
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len key : UInt64} {a : Descriptor} {heap : Heap}
open C.Views.Lanes (word)

variable {k : Shape w p} {x : UInt8}
variable (h : At k s a i end_ key)
include h

private theorem below : C.Views.test (lookup w.vars s) (less p) = some (decide (i < end_)) :=
  condition ((asWord h.index).lt (asWord h.stopAt))

private theorem equal : C.Views.test (lookup w.vars s) (done p) = some (decide (i = end_)) :=
  condition ((asWord h.index).equal (asWord h.stopAt))

private theorem fits : C.Views.test (lookup w.vars s) (within p) = some (decide (i < a.len)) :=
  condition ((asWord h.index).lt (asWord (sizeField h.descriptor)))

private theorem loaded (spec : loads p g b) (in_ : i < a.len) (read : a.load? heap i = some x) :
    (Block.byte g b).eval w.vars s heap = some (.running ⟨b.success,temp k s x,heap⟩) := by
  obtain ⟨v,idx,act,guard_⟩ := spec
  have allow : enabled (lookup w.vars s) g = some true := by
    rcases guard_ with rfl | rfl
    · rfl
    · simp [enabled,fits h,in_]
  have index_ := integer h.index
  simp [Block.eval,C.Views.access,allow,v,idx,act,index_,h.descriptor,read,Paint.storeSlot k.valid.2.1 h.ix]

private theorem sensor (x : UInt8) :
    lookup w.vars (temp k s x) (.outer p.last) = some (integerCell x.toUInt64) := by
  have raw := k.valid.2.1
  obtain ⟨num,size⟩ := wide raw
  have hit : readWord (temp k s x) k.pos.last = some x.toUInt64 := by simp [readWord,temp,Paint.slot,h.ix]
  generalize p.last = q at num ⊢
  cases q with
  | field => simp [C.Views.number?] at num
  | name | deref => simp [lookup,num,size,hit]

private theorem accepted (pass : p.query.permit key x = some true) (yes : takes p e dir) :
    C.Views.test (lookup w.vars (temp k s x)) e = some dir := by
  rcases yes with ⟨needle,rfl,same⟩ | ⟨refs,check⟩
  · have ne : x.toUInt64 ≠ key := by simpa [Query.permit,needle] using pass
    have val_ : readWord (temp k s x) k.pos.last = some x.toUInt64 := by simp [temp,Paint.slot,h.ix,readWord]
    have sample := asWord (cell k.valid.2.1 val_)
    have seek := asWord (h.keep x).argument
    rcases same with rfl | rfl
    · have no : (x.toUInt64 == key) = false := by simp [ne]
      exact (condition (sample.equal seek)).trans (congrArg some no)
    · have no : (key == x.toUInt64) = false := by simp [Ne.symm ne]
      exact (condition (seek.equal sample)).trans (congrArg some no)
  · have eq : e.eval (lookup w.vars (temp k s x)) = e.eval (C.Views.Seeking.sensor p.last x) := by
      apply Scoped.reads_value
      intro o mem
      rw [refs _ mem,sensor h x]
      simp [C.Views.Seeking.sensor]
    unfold C.Views.test
    rw [eq]
    exact check x (Lanes.item x) (h.possible pass)

omit h
def frame (k : Shape w p) (s : Slots) (idx : UInt64) (x : UInt8) : Phase → Slots
  | .enter | .read => s
  | .loaded => temp k s x
  | .advanced => written k s x (idx+1)

include h
theorem move (span : i < end_) (fit : i < a.len) (read : a.load? heap i = some x) (ok : p.query.permit key x = some true)
    (act : C.Views.Seeking.Action p status b next lbl) :
    b.eval w.vars (frame k s i x status) heap = some (.running ⟨lbl,frame k s i x next,heap⟩) := by
  cases act with
  | jump => rfl
  | below => simp [Block.eval,frame,below h,span]
  | equal =>
    have ne : i ≠ end_ := by intro e; simp [e] at span
    simp [Block.eval,frame,equal h,ne]
  | sample rule => exact loaded h rule fit read
  | take rule => simp [Block.eval,frame,accepted h ok rule]
  | skip rule => simp [Block.eval,frame,accepted h ok rule]
  | step =>
    have pos := h.keep x
    have add : C.Views.value (lookup w.vars (temp k s x)) (inc p) = some (i+1) := integer (CountedLoop.increased pos.index)
    simp [Block.eval,frame,add,Paint.storeSlot k.valid.1 pos.idx]

end ViveProofs.Renderer.Views.Seeking
