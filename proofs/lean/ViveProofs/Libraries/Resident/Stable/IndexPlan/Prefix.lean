-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Resident.Stable.Indices
import ViveProofs.Libraries.Resident.Stable.Model.Passes

namespace ViveProofs.Libraries.Resident.Stable

open Vive.Core Reference Library IndexedSort

namespace Indices

/-- The output is filled up to k. If the rest is later filled with
    sorted runs, the prefix already joins them into a completed pass. -/
def Written (order : Order Nat) (n width k : Nat) (dst : Indices) :=
  ∀ end_, Indices.Changed k n dst end_ → Runs order end_.map n width k →
    Runs order end_.map n width 0

theorem Written.initial : Written order n width 0 dst := fun _ _ r => r

theorem Written.completed (h : Written order n width n dst) : Runs order dst.map n width 0 :=
  h dst .refl .done

theorem Written.extend (h : Written order n width k dst) (active : k < n) (change : Indices.Changed k (edge k width n) dst mid)
    (merged : Run order mid.map k (edge k width n)) : Written order n width (edge k width n) mid := by
  intro end_ update tail
  apply h end_ ((change.extend (Nat.le_refl _) Edge.upper).trans
    (update.extend (Edge.lower (Nat.le_of_lt active)) (Nat.le_refl _)))
  exact .more active (update.before merged) tail

end Indices

end ViveProofs.Libraries.Resident.Stable
