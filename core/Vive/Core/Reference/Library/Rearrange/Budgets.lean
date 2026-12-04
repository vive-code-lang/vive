-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Library.Rearrange.Rotate

/-! Instruction budgets shared by the Core and C range workers. -/
namespace Vive.Core.Reference.Library.Rearrange

def reverseSteps (x : Input) : Nat :=
  if x.valid then Reverse.cost (x.stop.toNat-x.first.toNat)+5 else if x.first.toNat ≤ x.stop.toNat then 4 else 3

theorem Reverse.Certificate.runs (h : Reverse.Certificate q) (x : Input) : (reverse x).runs p q (reverseSteps x) := by
  by_cases ok : x.valid
  · simp only [reverseSteps,if_pos ok,Adapter.Call.runs,reverse,decide_eq_true ok]
    exact h.accepts (r := x.range) x.fits ok.1 ok.2
  · simp only [reverseSteps,if_neg ok,Adapter.Call.runs,reverse,decide_eq_false ok]
    exact h.rejects (r := x.range) x.fits ok

def rotateSteps (x : Split) : Nat :=
  if x.region.ordered x.xs.length then Rotate.labels (x.middle.toNat-x.first.toNat) (x.stop.toNat-x.middle.toNat)
  else Rotate.refusal x.first.toNat x.middle.toNat x.stop.toNat

theorem Rotate.Certificate.runs (h : Rotate.Certificate p q) (x : Split) : (rotate x).runs p q (rotateSteps x) := by
  by_cases ok : x.region.ordered x.xs.length
  · simp only [rotateSteps,if_pos ok,Adapter.Call.runs,rotate,decide_eq_true ok]
    exact h.counted x.fits ok
  · simp only [rotateSteps,if_neg ok,Adapter.Call.runs,rotate,decide_eq_false ok]
    exact h.rejects x.fits ok

end Vive.Core.Reference.Library.Rearrange
