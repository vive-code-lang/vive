-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Backing
import Vive.Core.Reference.Machine

namespace Vive.Core.Loops

/-- The preflight effect used by planning corresponds to the original frame,
    stack and memory, including when the callee's refusal targets the same PC. -/
theorem EffectPlan.windowPreflight (effects : EffectPlan) (graph : Checked)
    (policy : RunPolicy) (f : Reference.Machine.Frame) (stack mem)
    (site : f.proc.code[f.pc]? = some (.step (.call name types args (w :: ws)) yes no))
    (refused : Reference.prepareCall f.slots args (w :: ws) = .ok none) :
    effects.onEdge f.proc f.pc .preflight = {} ∧
      Reference.Machine.advance graph policy f stack mem =
        .ok (.next {f with pc := no} stack mem) := by
  constructor
  · rw [EffectPlan.onEdge, site]
    rfl
  · simp [Reference.Machine.advance, site, refused, bind, Except.bind, pure, Except.pure]

/-- The interval test accounts for the complete access widths. When the
    backing is common, no valid pair of offsets can designate the same cell. -/
theorem Backing.apart_offsets {a b : Backing} (proved : a.apart b = true)
    (leftStart : a.offset = some x) (leftSize : a.size = some n)
    (rightStart : b.offset = some y) (rightSize : b.size = some m)
    (inLeft : i < n) (inRight : j < m) : x+i ≠ y+j := by
  simp [Backing.apart, leftStart, leftSize, rightStart, rightSize] at proved
  have apart : ((n = 0 ∨ m = 0) ∨ decide (x+n ≤ y) = true) ∨ decide (y+m ≤ x) = true := proved.2
  simp only [decide_eq_true_eq] at apart
  omega

end Vive.Core.Loops
