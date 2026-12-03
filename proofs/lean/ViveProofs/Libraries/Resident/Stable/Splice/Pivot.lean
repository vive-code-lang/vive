-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Splice.Recur

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Splice

variable {p : Checked} {pol : RunPolicy} {t : Target p} {w : Window} {m : Memory}
  {xs ys : Storage} {lo mid hi a b : Nat} (g : Layout p t)
  (more : Smaller p pol t w m (hi-lo))
  (cmp : Comparisons g w) (h : Ready w xs lo mid hi)

include g more cmp h

private theorem left (wide : 2 ≤ mid-lo) (s : Bank) :
    PC p pol t 24 m (lengths w xs lo mid hi s) (result w xs lo mid hi m) := by
  have limit := h.size
  have middle := h.facing.upper
  have span := w.sized
  let k := lo + (mid-lo)/2
  have low : lo < k := by unfold k; omega
  have high : k < mid := by unfold k; omega
  obtain ⟨_,v,ran,post⟩ := Bound.worker (pol := pol) (m := m) (up := false) g.search h.valid h.size
    (show k < w.n by omega) cmp.search h.facing.right h.facing.upper
  refine At.compute (g.body.site 24) 12 (shifted (show mid-lo < UInt64.size by omega) 1 (by decide)) rfl ?_
  refine At.compute (g.body.site 25) 13 (add lo ((mid-lo)/2)) rfl ?_
  refine At.call g.pivot (g.body.site 26) (·.set 14 (v.bind reg)) ran rfl (by exact Nat.le_refl 9)
    (restore_set (by simp) rfl) ?_
  cases v with
  | none => exact reject g h.valid post rfl
  | some j =>
    refine At.jump (g.body.site 27) ?_
    exact At.rebase (divide g more h (SplitAt.leftPivot h.facing low high post)) rfl

private theorem right (wide : 2 ≤ hi-mid) (s : Bank) :
    PC p pol t 28 m (lengths w xs lo mid hi s) (result w xs lo mid hi m) := by
  have limit := h.size
  have middle := h.facing.upper
  have span := w.sized
  let k := mid + (hi-mid)/2
  have low : mid < k := by unfold k; omega
  have high : k < hi := by unfold k; omega
  obtain ⟨_,v,ran,post⟩ := Bound.worker (pol := pol) (m := m) (up := true) g.search h.valid (Nat.le_trans h.facing.upper h.size)
    (show k < w.n by omega) cmp.search h.facing.left h.facing.lower
  refine At.compute (g.body.site 28) 12 (shifted (show hi-mid < UInt64.size by omega) 1 (by decide)) rfl ?_
  refine At.compute (g.body.site 29) 14 (add mid ((hi-mid)/2)) rfl ?_
  refine At.call g.pivot (g.body.site 30) (·.set 13 (v.bind reg)) ran rfl (by exact Nat.le_refl 9)
    (restore_set (by simp) rfl) ?_
  cases v with
  | none => exact reject g h.valid post rfl
  | some j =>
    exact At.rebase (divide g more h (SplitAt.rightPivot h.facing low high post)) rfl

theorem pivot (wide : 2 ≤ mid-lo ∨ 2 ≤ hi-mid) (s : Bank) :
    PC p pol t 23 m (lengths w xs lo mid hi s) (result w xs lo mid hi m) := by
  have limit := h.size
  have middle := h.facing.upper
  have span := w.sized
  refine At.lt (g.body.site 23) (show hi-mid < UInt64.size by omega) (show mid-lo < UInt64.size by omega) rfl rfl ?_ ?_
  · intro larger; exact left g more cmp h (by omega) s
  · intro smaller; exact right g more cmp h (by omega) s

end Splice

end ViveProofs.Libraries.Resident.Stable
