-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Output

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {w : Indices} {x : Entry.Needle v} {r : Row}

private theorem marker (g : Layout p q v.projection) (b : Block w a h r) (width : w.size < UInt64.size)
    (yes : h=0 → Runs p pol q m 36 (focus x root w free a i) P)
    (no : h≠0 → Runs p pol q m 41 (focus x root w free a i) P) :
    Runs p pol q m 33 (focus x root w free a i) P := by
  have := b.hdr.size
  intro s
  refine At.bin (g.body.site 33) (add a 10) rfl ?_
  refine Indices.load (g.body.site 34) w (i:=a+10) rfl rfl (by omega) (by omega) ?_
  refine Resident.testEq (g.body.site 35) (j:=0) rfl rfl (w.sized _) (by decide) ?_ ?_
  · intro empty
    by_cases zero : h=0
    · exact At.rebase (yes zero) rfl
    exact (b.edge zero empty).elim
  intro on
  exact At.rebase (no (fun off => on (b.hdr.marker off))) rfl

theorem scan (g : Layout p q v.projection) (b : Block w a h r) (pool : Pool w (outside++(r.part a).pages) free)
    (small : r.count<9) (order : Binds v.toStore lo r.slots) (window : Entry.Window x lo (lo+r.slots.length))
    (more : h≠0 → ∀ i, i ≤ r.count → Entry.Window x (lo+r.start i) (lo+r.stop i) →
      Runs p pol q m 41 (focus x root w free a i) (post x root w outside (r.part a) (h+1) lo m)) :
    Runs p pol q m 25 (focus x root w free a pos) (post x root w outside (r.part a) (h+1) lo m) := by
  obtain ⟨_,i,hit,ran,choice⟩ := Search.scan (pol:=pol) (m:=m) g.scan pool.width b order window pos
  intro s
  refine At.clear (g.body.site 25) 22 rfl ?_
  refine At.borrow (g.body.site 26) (.owner w.id_ w.table) rfl ?_
  refine At.borrow (g.body.site 27) v.entries rfl ?_
  refine At.call g.links.scan (g.body.site 28) (fun b => (b.set 21 (reg i)).set 22 (hit.map Value.word))
    ran rfl (restore_pair rfl) ?_
  cases choice with
  | found low key =>
    refine At.endLoans (g.body.site 68) rfl ?_
    have yes : post x root w outside (r.part a) (h+1) lo m true (answer x root w free (.resident (r.key i))) m := by
      rw [order.key low]
      exact ⟨w,free,_,r.part a,rfl,rfl,rfl,.refl b pool,.hit key⟩
    exact At.rebase (resident g .scan yes) rfl
  | child low span =>
    refine At.endLoans (g.body.site 69) rfl ?_
    refine At.rebase (marker g b pool.width ?_ (fun on => more on _ low span)) rfl
    intro zero
    subst h
    have rank := b.kids.flatRank low
    obtain ⟨absent,at_⟩ := span.empty (by omega)
    exact leaf g ⟨w,free,_,r.part a,rfl,rfl,rfl,.refl b pool,.put absent (by omega) (.leaf b low small)⟩

end ViveProofs.Libraries.BTree.Insert
