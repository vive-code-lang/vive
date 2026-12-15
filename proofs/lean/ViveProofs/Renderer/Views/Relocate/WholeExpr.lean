-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Relocate.WholeMove
import ViveProofs.Renderer.Views.Relocate.Frozen
import ViveProofs.Renderer.Views.Relocate.Slots

/-! Evaluate the parsed memmove guard, both range offsets and
    the preloaded last-sample index on the current C frame. -/
namespace ViveProofs.Renderer.Views.Relocate.Direct
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Counted (operand)
open Renderer.Workers (WordVal)
variable {get : C.Scalar.Lookup} {w : C.Views.Worker} {p : Whole}
  {c : Check w p.project} {s : C.Views.Slots} {j : Job}

private theorem nonzero (h : WordVal get e x) : Test get (.binary .ne e (.literal .int 0)) (x != 0) := by
  unfold Test
  rw [eval_binary .ne h (show Eval get (.literal .int 0) .int 0 from rfl)]
  change some (C.Scalar.truth (C.Scalar.CType.u64.convert x.toNat != 0)) = _
  rw [Workers.word_cast]
  have test : ((x.toNat : Int) != 0) = (x != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp [←UInt64.toNat_inj]; omega
  rw [test]

private theorem sub (a : WordVal get e x) (b : WordVal get f y) : WordVal get (.binary .sub e f) (x-y) :=
  (eval_binary .sub a b).trans (Words.sub x y)

private theorem backwards (a : WordVal get e x) (b : WordVal get f y) :
    WordVal get (.binary .sub (.cast .u64 e) f) (x-y) :=
  sub (eval_cast_eq a (word_range x)) b

/-- If either subtraction wraps, the larger lower endpoint leaves
    too little room for the complete span. -/
private theorem lowGuard (x y n len : UInt64) :
    ((x-n ≤ y-n && y-n ≤ len && n ≤ len-(y-n)) : Bool) = (x ≤ y && y ≤ len && n ≤ x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,decide_eq_true_eq,UInt64.le_iff_toNat_le,UInt64.toNat_sub]
  have := x.toNat_lt
  have := y.toNat_lt
  have := n.toNat_lt
  have := len.toNat_lt
  omega

private theorem plus (a : WordVal get e x) (b : WordVal get f y) : WordVal get (.binary .add e f) (x+y) :=
  (eval_binary .add a b).trans (Words.add x y)

private theorem less (a : WordVal get e x) (b : WordVal get f y) : Test get (.binary .le e f) (x ≤ y) :=
  (asWord a).le (asWord b)

private theorem dec (h : WordVal get e x) : WordVal get (.binary .sub e (.literal .int 1)) (x-1) :=
  (eval_binary .sub h (show Eval get (.literal .int 1) .int 1 from rfl)).trans (Words.sub x 1)

variable (a : Inputs c j s)
include a

private theorem order : p.down = j.down := a.order
private theorem rd : WordVal (lookup w.vars s) (operand p.read) j.src := cell (c.word .read) a.read
private theorem wr : WordVal (lookup w.vars s) (operand p.write) j.dst := cell (c.word .write) a.write
private theorem laps : WordVal (lookup w.vars s) (operand p.laps) j.laps := cell (c.word .laps) a.laps
private theorem len : WordVal (lookup w.vars s) (operand (.field p.view "len")) j.view.len := by
  have hit : getView w.vars s p.project.view = some j.view := by simp [getView,c.descriptor,a.view]
  exact sizeField hit

theorem conditionValue : test (lookup w.vars s) p.guard_ = some j.direct := by
  let x := rd a
  let y := wr a
  let n := laps a
  let k := len a
  have nz := nonzero n
  unfold Whole.guard_ Whole.lower Job.direct
  rw [order a]
  cases j.down
  · have v := eval_and (eval_and (eval_and nz (less y x)) (less x k)) (less n (sub k x))
    simpa [Bool.and_assoc] using condition v
  · let src := backwards x n
    let dst := backwards y n
    have v := eval_and (eval_and (eval_and nz (less src dst)) (less dst k)) (less n (sub k dst))
    rw [←lowGuard]
    simpa [Bool.and_assoc] using condition v

theorem lastValue : WordVal (lookup w.vars s) p.finalIndex j.last := by
  unfold Whole.finalIndex Whole.lower Job.last
  rw [order a]
  cases j.down
  · exact dec (plus (rd a) (laps a))
  · exact backwards (rd a) (laps a)

private theorem lower (val : WordVal (lookup w.vars s) (operand key) n) (fit : j.fits n) :
    WordVal (lookup w.vars s) (p.lower key) (j.low n j.laps.toNat).toUInt64 := by
  unfold Whole.lower Job.low
  rw [order a]
  cases eq : j.down
  · simpa using val
  · have ok := (show j.laps.toNat ≤ n.toNat ∧ _ from by simpa [Job.fits,eq] using fit).1
    have index_ : (n.toNat-j.laps.toNat).toUInt64 = n-j.laps := by simpa using UInt64.ofNat_sub ok
    simpa [index_] using backwards val (laps a)

theorem sources (go : j.direct) :
    WordVal (lookup w.vars s) (p.lower p.read) (j.low j.src j.laps.toNat).toUInt64 ∧
    WordVal (lookup w.vars s) (p.lower p.write) (j.low j.dst j.laps.toNat).toUInt64 := by
  obtain ⟨_,_,fit⟩ := steady.mp go
  exact ⟨lower a (rd a) fit.src,lower a (wr a) fit.dst⟩

end ViveProofs.Renderer.Views.Relocate.Direct
