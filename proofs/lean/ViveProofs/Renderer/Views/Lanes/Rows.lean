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

private theorem accepted (hit : readWord s k.pos.last = some x.toUInt64) (pass : p.trial x = some true) (yes : takes p e dir) :
    C.Views.test (lookup w.vars s) e = some dir := by
  have eq : e.eval (lookup w.vars s) = e.eval (C.Views.Lanes.ordinary p x) := by
    apply Scoped.reads_value
    intro o mem
    rw [yes.1 _ mem,lookup_word k.valid.2.1 hit]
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
  | below => simp [Block.eval,frame,less,test_lt h.index h.stopAt,span]
  | equal =>
    have ne : i ≠ end_ := by intro e; simp [e] at span
    simp [Block.eval,frame,done,test_eq h.index h.stopAt,ne]
  | sample rule =>
    rw [opened]
    exact load_byte rule h.descriptor h.index fit read (Paint.storeSlot k.valid.2.1 h.ix)
  | take here rule => simp [Block.eval,accepted (present h here) ok rule]
  | skip here rule => simp [Block.eval,accepted (present h here) ok rule]
  | reduce hit => exact adds (h.keep x) hit (present h (ph:=.receiving) rfl)
  | check =>
    have upper := UInt64.toNat_lt end_
    have lower := UInt64.lt_iff_toNat_lt.mp span
    have room : i ≤ (UInt64.size-2).toUInt64 := UInt64.le_iff_toNat_le.mpr (by
      change i.toNat ≤ 2^64-2
      omega)
    have cursor := (h.put x x.toUInt64).index
    have pass := condition ((asWord cursor).le (asWord (eval_literal (word_range (UInt64.size-2).toUInt64))))
    simp [Block.eval,frame,canIncrement,pass,room]
  | step =>
    have pos := h.put x x.toUInt64
    have add : C.Views.value (lookup w.vars (put k s x x.toUInt64)) (inc p) = some (i+1) := integer (CountedLoop.increased pos.index)
    simp [Block.eval,frame,add,Paint.storeSlot k.valid.1 pos.idx]
end ViveProofs.Renderer.Views.Lanes
