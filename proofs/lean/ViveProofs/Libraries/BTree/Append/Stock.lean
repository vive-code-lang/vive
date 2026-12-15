-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Append.Model
import ViveProofs.Libraries.BTree.Repack.Stock

namespace ViveProofs.Libraries.BTree.Append

open Relations (Trees)
variable {t : Trees}

/-- Both trees can receive the next insertion, including the
    emptied second tree whose allocations were recycled. -/
theorem Outcome.available (g : Outcome t pol m yes a b out)
    (left : Insert.Available t.a) (right : Insert.Available t.b) : Insert.Available a ∧ Insert.Available b := by
  cases g with
  | unchanged _ | overflow _ | denied _ _ _ _ => exact ⟨left,right⟩
  | swapped _ _ => exact ⟨right,left⟩
  | @merged _ dst _ h nodes stop _ _ _ _ _ buf history built saved =>
    let v := rebuilt buf.base dst nodes stop built.size
    have count : v.cells.size=capacity t := history.width.trans buf.size
    have same : v.nodes.size=buf.base.nodes.size := built.size
    have reserve : 20*(v.cells.size/4+3)≤v.nodes.size := by rw [count,same];exact buf.reserve
    have links : v.cells.size≤v.links.size := by rw [count];exact buf.links
    exact ⟨built.available (v:=v) rfl rfl buf.freeNode reserve links rfl buf.free dst.index,saved.ready right⟩

end ViveProofs.Libraries.BTree.Append
