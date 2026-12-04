-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.Storing
import ViveProofs.Renderer.Views.Counted.State
import ViveProofs.Renderer.Motion.Facts

/-! Follow the actual scalar labels for one byte accepted by the
    speculative C loop. Each branch sees the same sampled byte
    and the last assignment advances the physical cursor once. -/
namespace ViveProofs.Renderer.Views.Lanes
open Vive C.Views C.Views.Lanes
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len : UInt64} {a : Descriptor} {heap : Heap}
variable {k : Shape w p} {x : UInt8}
variable (h : At k s a i end_)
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

omit h

private theorem sensor (hit : readWord s k.pos.last = some x.toUInt64) :
    lookup w.vars s (.outer p.last) = some (integerCell x.toUInt64) := by
  have raw := k.valid.2.1
  obtain ⟨num,size⟩ := wide raw
  generalize p.last = q at num ⊢
  cases q with
  | field => simp [C.Views.number?] at num
  | name | deref => simp [lookup,num,size,hit]

private theorem accepted (hit : readWord s k.pos.last = some x.toUInt64) (pass : p.trial x = some true) (yes : takes p e dir) :
    C.Views.test (lookup w.vars s) e = some dir := by
  have eq : e.eval (lookup w.vars s) = e.eval (C.Views.Lanes.ordinary p x) := by
    apply Scoped.reads_value
    intro o mem
    rw [yes.1 _ mem,sensor hit]
    simp [C.Views.Lanes.ordinary]
  unfold C.Views.test
  rw [eq]
  exact yes.2 x (item x) pass

def frame (k : Shape w p) (s : Slots) (idx : UInt64) (x : UInt8) : Phase → Slots
  | .enter | .read => s
  | .receiving => temp k s x
  | .loaded => put k s x x.toUInt64
  | .advanced => publish k s x x.toUInt64 (idx+1)

private theorem opened : frame k s i x (startPhase p) = temp k s x := by
  cases proof : p.target <;> simp [frame,startPhase,put,adjust,proof]

include h
private theorem present (here : Phase.sampled ph) : readWord (frame k s i x ph) k.pos.last = some x.toUInt64 := by
  cases ph with
  | enter | read => cases here
  | loaded => exact h.lastPut x _
  | receiving => simp [frame,readWord,temp,Paint.slot,h.ix]
  | advanced =>
    have apart : k.pos.cursor ≠ k.pos.last := k.valid.2.2.2.2.2.1
    simpa [frame,publish,readWord,Paint.slot,apart] using h.lastPut x x.toUInt64

private theorem adds (sel : p.target = some dst) (last : readWord s k.pos.last = some x.toUInt64) :
    (Block.assign dst (update p dst) lbl).eval w.vars s heap =
    some (.running ⟨lbl,adjust k s x.toUInt64,heap⟩) := by
  have here := (ready k sel).1
  have total := h.accValue sel
  have av := cell here total
  have bv := cell k.valid.2.1 last
  have eq : C.Views.value (lookup w.vars s) (update p dst) = some (p.method.combine (accumulator k s) x.toUInt64) :=
    integer ((eval_binary p.method.op av bv).trans (join _ _ _))
  simp [Block.eval,eq,adjust,sel,Paint.storeSlot here (Paint.bound total)]

theorem move (span : i < end_) (fit : i < a.len) (read : a.load? heap i = some x) (ok : p.trial x = some true)
    (act : C.Views.Lanes.Action p status b next lbl) :
    b.eval w.vars (frame k s i x status) heap = some (.running ⟨lbl,frame k s i x next,heap⟩) := by
  cases act with
  | jump => rfl
  | below => simp [Block.eval,frame,below h,span]
  | equal =>
    have ne : i ≠ end_ := by intro e; simp [e] at span
    simp [Block.eval,frame,equal h,ne]
  | sample rule => rw [opened]; exact loaded h rule fit read
  | take here rule => simp [Block.eval,accepted (present h here) ok rule]
  | skip here rule => simp [Block.eval,accepted (present h here) ok rule]
  | reduce hit => exact adds (h.keep x) hit (present h (ph:=.receiving) rfl)
  | step =>
    have pos := h.put x x.toUInt64
    have add : C.Views.value (lookup w.vars (put k s x x.toUInt64)) (inc p) = some (i+1) := integer (CountedLoop.increased pos.index)
    simp [Block.eval,frame,add,Paint.storeSlot k.valid.1 pos.idx]
end ViveProofs.Renderer.Views.Lanes
