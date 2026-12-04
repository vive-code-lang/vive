-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Family.Projection

namespace ViveProofs.Parser.Family.Projection
open Vive.Surface.Frame Vive.Surface.Frame.CodeProjection

/-- Sorting by member spelling preserves whole rows, including their origins. -/
def Ordered (before after : List ExpandedRow) :=
  after.Perm before ∧ after.Pairwise (fun a b => label a ≤ label b)

private abbrev Key := String × ExpandedRow

theorem ordered (rows : Array ExpandedRow) : Ordered rows.toList (byName rows).toList := by
  let keys := rows.toList.map fun r => (label r,r)
  let cmp := fun (a b : Key) => decide (a.1 ≤ b.1)
  have trans (a b c : Key) : cmp a b → cmp b c → cmp a c := by
    simp only [cmp,decide_eq_true_eq]
    exact String.le_trans
  have total (a b : Key) : (cmp a b || cmp b a) := by
    simpa [cmp] using String.le_total a.1 b.1
  have perm := List.mergeSort_perm keys cmp
  have keyed (x : Key) (hx : x ∈ keys.mergeSort cmp) : label x.2 = x.1 := by
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hx)
    rfl
  change Ordered _ ((keys.mergeSort cmp).map Prod.snd)
  constructor
  · simpa [keys,Function.comp_def] using perm.map Prod.snd
  · rw [List.pairwise_map]
    refine List.Pairwise.imp_of_mem ?_ (List.sorted_mergeSort trans total keys)
    intro a b ha hb le
    simpa [keyed a ha,keyed b hb,cmp] using le

end ViveProofs.Parser.Family.Projection
