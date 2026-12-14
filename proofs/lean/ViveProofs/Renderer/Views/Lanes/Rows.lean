-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Lanes.Storing
import ViveProofs.Renderer.Motion.Facts

/-! Follow the actual scalar labels for one byte accepted by the
    speculative C loop. Each branch sees the same sampled byte
    and the last assignment advances the physical cursor once. -/
namespace ViveProofs.Renderer.Views.Lanes
open Vive C.Views C.Views.Lanes
variable {w : Worker} {p : Plan} {s t : Slots} {i end_ len : UInt64} {a : Descriptor} {heap : Heap}
variable {k : Layout w p} {x : UInt8}
variable (h : At k s a i end_)

theorem accepted {permit : UInt8 → Prop} (hit : readWord s k.pos.last = some x.toUInt64)
    (yes : localTest p.last permit e dir) (pass : permit x) :
    C.Views.test (lookup w.vars s) e = some dir := by
  have eq : e.eval (lookup w.vars s) = e.eval (sensor p.last x) := by
    apply Scoped.reads_value
    intro o mem
    rw [yes.1 _ mem,lookup_word k.valid.2.1 hit]
    simp [sensor]
  unfold C.Views.test
  rw [eq]
  exact yes.2 x (item x) pass

def frame (k : Layout w p) (s : Slots) (idx : UInt64) (x : UInt8) : Phase → Slots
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

abbrev Chosen (k : Layout w p) (s : Slots) (i : UInt64) (x : UInt8) (select : Choice) :=
  ∀ ph e dir, select ph e dir → C.Views.test (lookup w.vars (frame k s i x ph)) e = some dir

theorem chosen (ok : p.trial x = some true) : Chosen k s i x (chooses p) :=
  fun _ _ _ rule => accepted (present h rule.1) rule.2 ok

theorem move (span : i < end_) (fit : i < a.len) (read : a.load? heap i = some x) (ok : Chosen k s i x select)
    (act : C.Views.Lanes.Action p select status b next lbl) :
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
  | take rule | skip rule => simp [Block.eval,ok _ _ _ rule]
  | reduce hit => exact adds (h.keep x) hit (present h (ph:=.receiving) rfl)
  | check =>
    have pass := advanceTest (r:=p.range) (h.put x x.toUInt64).index span
    simp [Block.eval,frame,pass]
  | step unit =>
    have pos := h.put x x.toUInt64
    have add := unitSum unit pos.index
    simp [Block.eval,frame,add,Paint.storeSlot k.valid.1 pos.idx]
end ViveProofs.Renderer.Views.Lanes
