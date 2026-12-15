-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Trace
import Vive.Core.IR.Comparison.Proof

/-! Evaluate the comparison, cursor updates and byte operations of a
    single residual lane against the current C word objects. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Counted (constant operand)
open Workers (WordVal)
variable {w : C.Views.Worker} {p : Plan} {c : Check w p} {s : C.Views.Slots} {j : Job} {m : Heap}
variable (a : Inputs c j s) (t : Cells)

variable {get : C.Scalar.Lookup}

private theorem fixed (k : UInt64) : WordVal get (constant k) k := eval_literal (word_range k)

private def changeBy (down : Bool) (x : UInt64) := if down then x-1 else x+1

private theorem shift (pos : WordVal get (operand item) x) : C.Views.value get (inc dir item) = some (changeBy dir x) := by
  apply integer
  cases dir
  · exact (eval_binary .add pos (fixed 1)).trans (Words.add x 1)
  · exact (eval_binary .sub pos (fixed 1)).trans (Words.sub x 1)

include a

private theorem viewed : getView w.vars (board c s t) p.view = some j.view := by
  simp [getView,c.descriptor,a.descriptor]

private theorem edited : getView w.vars (board c s t) p.view true = some j.view := by
  simp [getView,c.mutable,a.descriptor]

theorem countdown :
    (c.route.block p .test).eval w.vars (board c s t) m =
      some (.running ⟨if t.laps == 0 then c.route.exit else p.body,board c s t,m⟩) := by
  let d := c.route.countdown
  have q : C.Views.test (access c s t) (d.test p.laps) =
      some (if t.laps == 0 then d.zero else !d.zero) := by
    rw [← Core.IR.Cmp.zeroEdge_eval d.edge]
    unfold Countdown.test
    split
    · exact condition (Words.cmp d.cmp (fixed d.k) (a.lapsAt t))
    · exact condition (Words.cmp d.cmp (a.lapsAt t) (fixed d.k))
  unfold access at q
  change (d.branch p.laps c.route.exit p.body).block.eval _ _ _ = _
  cases hz : d.zero <;> by_cases h : t.laps = 0 <;>
    simp [Countdown.branch,Countdown.order,Counted.Statement.block,hz,Block.eval,q,h]

theorem testRow (nonzero : t.laps ≠ 0) : Steps c s 1 .test t m (firstPhase p.down) t m := by
  apply movement
  simpa [point,nonzero,c.first] using countdown (m:=m) a t

theorem incSrc : Steps c s 1 .advanceSrc t m .advanceDst {t with read := if p.down then t.read-1 else t.read+1} m := by
  apply movement
  have x := shift (dir:=p.down) (a.readAt t)
  unfold access changeBy at x
  simp [Route.block,Block.eval,x,a.readSlot,point,Route.label]

theorem incDst : Steps c s 1 .advanceDst t m (afterAdvance p.down) {t with write := if p.down then t.write-1 else t.write+1} m := by
  apply movement
  have x := shift (dir:=p.down) (a.writeAt t)
  unfold access changeBy at x
  simp [Route.block,Block.eval,x,a.writeSlot,point]

theorem decrease : Steps c s 1 .decrement t m .latch {t with laps := t.laps-1} m := by
  apply movement
  have x := shift (dir:=true) (a.lapsAt t)
  unfold access changeBy at x
  simp [Route.block,Block.eval,x,a.lapsSlot,point,Route.label]

private theorem admit (pos : WordVal (access c s t) (operand item) i) (fit : i.toNat < j.view.len.toNat)
    (check : Bool) :
    enabled (lookup w.vars (board c s t)) (if check then some (guard_ p.view item) else none) = some true := by
  cases check
  · rfl
  · have ok := condition ((asWord pos).lt (asWord (sizeField (viewed a t))))
    rw [decide_eq_true (UInt64.lt_iff_toNat_lt.mpr fit)] at ok
    exact ok

theorem load (fit : t.read.toNat < j.view.len.toNat) (hit : j.view.load? m t.read = some b) :
    Steps c s 1 .fetch t m .put {t with sample := wordValue b.toUInt64} m := by
  apply movement
  have ok := admit a t (a.readAt t) fit c.route.loadFail.isSome
  have val := integer (a.readAt t)
  unfold access at val
  simp [Route.block,accessRow,Block.eval,C.Views.access,ok,val,viewed a t,hit,a.sampleSlot,point,Route.label]

theorem store (fit : t.write.toNat < j.view.len.toNat) (value_ : t.sample = wordValue b.toUInt64)
    (hit : j.view.store? m t.write b = some out) : Steps c s 1 .put t m (afterPut p.down) t out := by
  apply movement
  have ok := admit a t (a.writeAt t) fit c.route.storeFail.isSome
  have val := integer (a.writeAt t)
  have obs := integer (a.sampleAt t value_)
  unfold access at val obs
  simp [Route.block,accessRow,Block.eval,C.Views.access,ok,val,obs,edited a t,hit,point]

omit a in
theorem latch : Steps c s 1 .latch t m .test t m := movement c s rfl

end ViveProofs.Renderer.Views.Relocate
