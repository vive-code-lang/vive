-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Lend.Model

namespace ViveProofs.Libraries.BTree.Pages.Lend

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {x : Site} {w t : Indices} {back : Bool}

theorem stop (g : Layout p q back) (room : x.Room w) (a : adjust x back w t) (live : 1 ≤ count x back w) :
    ∀ s, At p pol q (if back then 20 else 19) (if back then 19 else 18) m (ready x back w t s) (post x back w m) := by
  have size := (adjustSame a).size
  have := room.width
  have := room.left.size
  have := room.right.size
  let donor := sibling x back
  let c := child x back
  let k := count x back w-1
  have low : donor < t.size := by unfold donor sibling; split <;> omega
  have high : c < t.size := by unfold c child; split <;> omega
  let out := args x back (finish x back w t)
  have done : post x back w m true out m := ⟨_,rfl,rfl,rfl,t,a,rfl⟩
  intro s
  cases back <;>
    refine At.bin (g.body.site _) (IndexedSort.subtract live) rfl ?_ <;>
    refine Indices.store (g.body.site _) t (i:=donor) (j:=k) rfl rfl rfl low (by omega) ?_ <;>
    refine Indices.store (g.body.site _) (t.write donor k) (i:=c) (j:=5) rfl rfl rfl
      (by simpa using high) (by omega) ?_ <;>
    exact At.finish (g.body.site _) out rfl done

end ViveProofs.Libraries.BTree.Pages.Lend
