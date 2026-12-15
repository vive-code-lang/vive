-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Into.Reuse.Store
import ViveProofs.Libraries.BTree.Insert.Initial

namespace ViveProofs.Libraries.BTree.Into.Reuse

/-- The consuming cursor used the link allocation for its paths.
    Reset begins with both high water marks at their initial values,
    so no obsolete link or page belongs to the empty tree. -/
theorem available (fit : Fits v z) (enough : sized v) (ok : Consuming v s x) (no : ¬x.live)
    (old : Insert.Available v) : Insert.Available ((model fit enough ok no).model v.projection) := by
  let data := model fit enough ok no
  have size : data.slots.cells.size=v.cells.size := ok.items.size
  have links : data.links.size=v.links.size := ok.same.size
  have words : data.nodes.size=v.nodes.size := (same v).size
  obtain ⟨_,slots⟩ := old.slots
  apply Insert.storage data v.projection (by rw [size,links];exact slots.links)
  · intro on
    have pos : v.root≠0 := of_decide_eq_true on
    rcases old.index with blank|⟨_,_,_,stock⟩
    · exact (pos blank.root).elim
    rw [size,words]
    exact stock.reserved
  intro off
  have zero : v.root=0 := by simpa [data,model,active] using off
  rcases old.index with blank|⟨_,_,_,stock⟩
  · exact size.trans blank.capacity
  have := stock.addr
  have pos := (stock.root.live.addr (by omega)).1.positive
  omega

end ViveProofs.Libraries.BTree.Into.Reuse
