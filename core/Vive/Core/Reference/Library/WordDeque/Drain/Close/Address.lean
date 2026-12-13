-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.WordDeque.Drain.Close.Travel

/-! Normalize the first source/destination and each subsequent
    physical increment. A prefix moves backwards with stride
    capacity minus one. The suffix advances with stride one. -/
namespace Vive.Core.Reference.Library.WordDeque
variable {α : Type} [Resident α]

namespace Drain.Close
open Adapter

variable {s : Side}

def source0 (d : Cursor α) := (d.v.head+d.selected.first).toUInt64 - 1
def target0 (d : Cursor α) := source0 d + d.width.toUInt64
def source1 (d : Cursor α) := (d.v.head+d.selected.stop).toUInt64
def target1 (d : Cursor α) := (d.v.head+d.selected.first).toUInt64
def startSrc (d : Cursor α) (s : Side) := if s = .front then source0 d else source1 d
def startDst (d : Cursor α) (s : Side) := if s = .front then target0 d else target1 d
def indexSrc (d : Cursor α) (s : Side) := src s d.width d.selected.first
def indexDst (d : Cursor α) (s : Side) := dst s d.width d.selected.first
def moved (d : Cursor α) := d.v.pos d.width

theorem adjusted (d : Cursor α) (h : d.Valid) :
    DequeRead.wrapped (d.v.head+d.width).toUInt64 d.v.cap.toUInt64 = (moved d).toUInt64 :=
  h.ring.wrap _ (by have a := h.space; change d.base.len+d.width ≤ d.v.cap at a; omega)

private theorem prefixPos (d : Cursor α) (a : 0 < d.selected.first) :
    source0 d = (d.v.head+(d.selected.first-1)).toUInt64 := by
  unfold source0
  rw [show d.v.head+(d.selected.first-1)=d.v.head+d.selected.first-1 by omega]
  exact word_sub (show 1 ≤ d.v.head+d.selected.first by omega)

private theorem raw (d : Cursor α) (h : d.Valid) (n : 0 < count d s) :
    startSrc d s = (d.v.head+indexSrc d s).toUInt64 ∧ startDst d s = (d.v.head+indexDst d s).toUInt64 := by
  cases s
  · have a : 0 < d.selected.first := n
    have e := prefixPos d a
    simp [startSrc,startDst,indexSrc,indexDst,src,dst,target0,e,←Nat.add_assoc]
  · simp [startSrc,startDst,indexSrc,indexDst,src,dst,source1,target1,h.span]

theorem first_pair (x : Context α) (w : 0<x.d.width) (n : 0<count x.d s) :
    let d := x.d
    DequeRead.wrapped (startSrc d s) d.v.cap.toUInt64 = (d.v.pos (indexSrc d s)).toUInt64 ∧
    DequeRead.wrapped (startDst d s) d.v.cap.toUInt64 = (d.v.pos (indexDst d s)).toUInt64 := by
  let t := first x s w n #[]
  have a : indexSrc x.d s < x.d.v.cap := t.atSource
  have b : indexDst x.d s < x.d.v.cap := t.atTarget
  obtain ⟨aa,bb⟩ := raw x.d x.valid n
  dsimp only; rw [aa,bb]
  exact ⟨x.valid.ring.wrap _ (Nat.le_of_lt a),x.valid.ring.wrap _ (Nat.le_of_lt b)⟩

def destHead (d : Cursor α) (s : Side) := (Cursor.shift d.base d.width s).head
def boundedStep (i j : Nat) (s : Side) := if s = .front then j+1=i else j=i+1

private theorem increment {v : Ring α} (h : v.Valid) (a : i < v.cap) (b : j < v.cap) (go : boundedStep i j s) :
    DequeRead.wrapped (v.pos i+stride v s).toUInt64 v.cap.toUInt64 = (v.pos j).toUInt64 := by
  have le := h.position a
  have cap := h.fits
  rw [wrapped (by unfold stride; split <;> omega) h.word]
  cases s
  · change j+1=i at go
    rw [show j=i-1 by omega]; exact congrArg Nat.toUInt64 (h.minus (by omega) a)
  · change j=i+1 at go
    rw [go] at b ⊢
    exact congrArg Nat.toUInt64 (h.plus b)

namespace Trip
def nextSrc (t : Trip α s) := src s t.w t.hop
def nextDst (t : Trip α s) := dst s t.w t.hop
def speed (t : Trip α s) := stride t.v s
private theorem steps (t : Trip α s) (more : 1<t.count) :
    boundedStep t.source t.nextSrc s ∧ boundedStep t.target t.nextDst s := by
  cases s <;> simp [boundedStep,source,nextSrc,target,nextDst,src,dst,hop,step,count,left] at * <;> omega
theorem from_next (t : Trip α s) (more : 1<t.count) :
    DequeRead.wrapped (t.v.pos t.source+t.speed).toUInt64 t.v.cap.toUInt64 = (t.v.pos t.nextSrc).toUInt64 :=
  increment t.valid t.atSource (t.next more #[]).atSource (t.steps more).1
theorem to_next (t : Trip α s) (more : 1<t.count) :
    DequeRead.wrapped (t.v.pos t.target+t.speed).toUInt64 t.v.cap.toUInt64 = (t.v.pos t.nextDst).toUInt64 :=
  increment t.valid t.atTarget (t.next more #[]).atTarget (t.steps more).2
end Trip

end Drain.Close

end Vive.Core.Reference.Library.WordDeque
