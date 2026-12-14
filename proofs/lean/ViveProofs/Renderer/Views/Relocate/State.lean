-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Slots
import ViveProofs.Renderer.Views.Relocate.Positions

/-! At the head of a residual iteration the remaining count and
    both cursors depend only on the lap index. Publication after
    the helper applies the same updates to all three C objects. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Counted (operand)
open Renderer.Workers (WordVal)
variable {w : C.Views.Worker} {p : Plan} {c : Check w p} {j : Job} {s : C.Views.Slots}

def frame (j : Job) (i : Nat) (last : Option C.Views.Value) : Cells :=
  ⟨j.pos j.src i,j.pos j.dst i,j.laps-i.toUInt64,last⟩

def previous (c : Check w p) (s : C.Views.Slots) := (s[c.index .sample]?).getD none

def valueOf (c : Check w p) (s : C.Views.Slots) (o : Sample) :=
  o.last.elim (previous c s) (fun b => wordValue b.toUInt64)

def cursor (c : Check w p) (s : C.Views.Slots) (j : Job) (i : Nat) (o : Sample) :=
  frame j i (valueOf c s o)

private theorem occupied (h : readWord s i = some x) : s[i]? = some (wordValue x) := by
  unfold readWord at h
  split at h <;> cases h
  assumption

variable (a : Inputs c j s)
include a

theorem Inputs.capture : p.capture w.vars s = some j := by
  have rd := c.word .read
  have wr := c.word .write
  have len := c.word .laps
  simp only [Route.place] at rd wr len
  simp [Plan.capture,C.Views.Relocate.word,rd,wr,len,a.read,a.write,a.laps,getView,c.mutable,a.view,a.order]

theorem Inputs.initial : board c s (frame j 0 (previous c s)) = s := by
  apply retain
  intro u
  cases u <;> simp [Cells.value,frame,Job.pos,previous]
  · exact occupied a.read
  · exact occupied a.write
  · exact occupied a.laps
  · rw [Array.getElem?_eq_getElem (a.bound .sample)]
    rfl

theorem Inputs.readAt (t : Cells) : WordVal (access c s t) (operand p.read) t.read := a.get t (u:=.read) rfl
theorem Inputs.writeAt (t : Cells) : WordVal (access c s t) (operand p.write) t.write := a.get t (u:=.write) rfl
theorem Inputs.lapsAt (t : Cells) : WordVal (access c s t) (operand p.laps) t.laps := a.get t (u:=.laps) rfl
theorem Inputs.sampleAt (t : Cells) (hit : t.sample = wordValue x) :
    WordVal (access c s t) c.route.value x := by
  have pos := c.number .sample
  have read := numberCell pos (a.readCell t (u:=.sample) hit)
  unfold Route.value
  split
  · have cast := Renderer.eval_cast read .u64
    rw [Workers.word_cast] at cast
    exact cast
  · rename_i other
    have wide : word32 w.vars (c.index .sample) = false := Bool.eq_false_iff.mpr fun on => other (c.full .sample on).2
    rw [wide] at read
    exact read

theorem Inputs.lapsSlot (t : Cells) (x : UInt64) :
    putWord w.vars (board c s t) p.laps x = some (board c s {t with laps := x}) := a.writePort t .laps x
theorem Inputs.readSlot (t : Cells) (x : UInt64) :
    putWord w.vars (board c s t) p.read x = some (board c s {t with read := x}) := a.writePort t .read x
theorem Inputs.writeSlot (t : Cells) (x : UInt64) :
    putWord w.vars (board c s t) p.write x = some (board c s {t with write := x}) := a.writePort t .write x
theorem Inputs.sampleSlot (t : Cells) (x : UInt8) :
    putWord w.vars (board c s t) c.route.sample x.toUInt64 = some (board c s {t with sample := wordValue x.toUInt64}) := by
  apply a.put t .sample x.toUInt64
  intro _
  have bound := x.toNat_lt
  simpa using (show x.toNat < 2^32 by omega)

theorem Inputs.published (n : Nat) (t : Cells) :
    p.publish j w.vars (board c s t) n = some (board c s (frame j n t.sample)) := by
  simp [Plan.publish,a.lapsSlot,a.writeSlot,a.readSlot,frame]

theorem Inputs.publish : p.publish j w.vars s j.skip = some (board c s (frame j j.skip (previous c s))) := by
  have r := a.published j.skip (frame j 0 (previous c s))
  rw [a.initial] at r
  exact r

end ViveProofs.Renderer.Views.Relocate
