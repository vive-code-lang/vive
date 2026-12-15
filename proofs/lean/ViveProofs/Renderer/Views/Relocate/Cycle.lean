-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Rows

/-! Assemble the residual load, store and cursor updates in the
    order chosen by the loop. Both directions use seven labels per
    lane. After its load, the sample is independent of its old slot. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

variable {w : C.Views.Worker} {p : Plan} {c : Check w p} {s : C.Views.Slots} {j : Job} {m out : Heap}

def during (j : Job) (i : Nat) (last : Option C.Views.Value) : Cells :=
  ⟨j.address j.src i,j.address j.dst i,j.laps-i.toUInt64,last⟩

private def advanced (j : Job) (i : Nat) (last : Option C.Views.Value) : Cells :=
  ⟨j.pos j.src (i+1),j.pos j.dst (i+1),j.laps-i.toUInt64,last⟩

private theorem minusOne (x : UInt64) (i : Nat) : x - (i+1).toUInt64 = x-i.toUInt64-1 := by
  rw [show (i+1).toUInt64 = i.toUInt64+1 from UInt64.ofNat_add ..]
  simp only [UInt64.sub_eq_add_mul,UInt64.mul_add,UInt64.add_assoc]

private theorem lengths (c : Check w p) :
    p.front w = phaseSteps c .fetch + (if p.down then cursorSteps c else 0) ∧
    p.lapSteps w = 2 + phaseSteps c .fetch + phaseSteps c .put + cursorSteps c + phaseSteps c .decrement := by
  have fetch := c.row .fetch
  have put := c.row .put
  have first := c.row .advanceFirst
  have second := c.row .advanceSecond
  have dec := c.row .decrement
  cases dir : p.down <;>
    simp [Route.row,Route.label,Route.block,afterAdvance,afterPut,dir] at fetch put first second dec <;>
    simp [Plan.front,Plan.lapSteps,c.first,firstPhase,dir,Route.label,actionCost,fetch,put,first,second,dec,
      successor,accessRow,advance,phaseSteps,cursorSteps,Route.row] <;> omega

variable (a : Inputs c j s) {i : Nat} {last : Option C.Views.Value}
include a

theorem active (more : i < j.laps.toNat) : Steps c s 1 .test (frame j i last) m (firstPhase p.down) (frame j i last) m := by
  apply testRow a
  intro z
  have left := lessLeft (Nat.le_of_lt more)
  change j.laps-i.toUInt64 = 0 at z
  rw [z] at left
  change 0 = _ at left
  omega

private theorem pair : Steps c s (cursorSteps c) .advanceFirst (frame j i last) m (afterAdvance p.down) (advanced j i last) m := by
  have seq := incBoth a (m:=m) (frame j i last)
  unfold advanced
  rw [next j j.src,next j j.dst,←a.order]
  exact seq

private theorem before : Steps c s (if p.down then cursorSteps c else 0) (firstPhase p.down) (frame j i last) m .fetch (during j i last) m := by
  cases neg : p.down
  · simp [firstPhase,during,frame,Job.address,←a.order,neg]
    exact .done
  · simpa [firstPhase,afterAdvance,during,advanced,Job.address,←a.order,neg] using (pair a (i:=i) (last:=last) (m:=m))

private theorem afterWrite :
    Steps c s (if p.down then 0 else cursorSteps c) (afterPut p.down) (during j i last) m .decrement (advanced j i last) m := by
  cases neg : p.down
  · simpa [afterPut,afterAdvance,during,frame,Job.address,←a.order,neg] using (pair a (i:=i) (last:=last) (m:=m))
  · simp [afterPut,during,advanced,Job.address,←a.order,neg]
    exact .done

theorem front (room : Room j) (more : i < j.laps.toNat) (read : j.view.load? m (j.address j.src i) = some b) :
    Steps c s (p.front w) (firstPhase p.down) (frame j i last) m .put (during j i (wordValue b.toUInt64)) m := by
  have got := load a (during j i last) (within room.src more) read
  have seq := (before a (i:=i) (last:=last)).then_ got
  have len := (lengths c).1.symm
  rw [len] at seq
  exact seq

private theorem finishCycle : Steps c s (1+phaseSteps c .decrement) .decrement (advanced j i last) m .test (frame j (i+1) last) m := by
  have seq := (decrease a (m:=m) (advanced j i last)).then_ (latch _)
  unfold frame
  rw [minusOne]
  exact seq

theorem cycle (room : Room j) (more : i < j.laps.toNat) (read : j.view.load? m (j.address j.src i) = some b)
    (write : j.view.store? m (j.address j.dst i) b = some out) :
    Steps c s (p.lapSteps w) .test (frame j i last) m .test (frame j (i+1) (wordValue b.toUInt64)) out := by
  have ready := (active a (last:=last) more).then_ (front a room more read)
  let sample := wordValue b.toUInt64
  have stored := store a (during j i sample) (within room.dst more) rfl write
  have seq := ((ready.then_ stored).then_ (afterWrite a)).then_ (finishCycle a)
  have len : (1 + phaseSteps c .decrement) + ((if p.down then 0 else cursorSteps c) +
      (phaseSteps c .put + (p.front w + 1))) = p.lapSteps w := by
    rw [(lengths c).1,(lengths c).2]
    split <;> omega
  rwa [len] at seq

end ViveProofs.Renderer.Views.Relocate
