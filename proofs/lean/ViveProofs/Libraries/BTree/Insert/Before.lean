-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Insert.Rise
import ViveProofs.Libraries.BTree.Insert.Median

namespace ViveProofs.Libraries.BTree.Insert

open Vive.Core Reference Library IndexedSort Pages
open Resident.Stable (Indices)
variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {w u : Indices} {x : Entry.Needle v} {t : Site} {l r : Row} {c : Window} {s : Supply}

def changePages (w : Indices) (s : Supply) (b : Bank) :=
  ((b.set 3 w.slot).set 7 (reg s.top)).set 8 (reg s.head)

theorem beforeChild (g : Layout p q v.projection) (next : Loop p pol q m x root h)
    (full_ : Split.Full w t c h l k r) (pick : t.right=s.pick)
    (pool : Pool w (outside++(Merge.tree t c l k r).pages) s) (size : 20*(v.cells.size/4+3) ≤ w.size)
    (stock : Allowance w outside (Merge.tree t c l k r) v.cells.size) (order : Binds v.toStore lo (Merge.tree t c l k r).slots)
    (range : Entry.Window x (lo+(c.wrap (.one (Merge.child t l k r))).start t.pos)
      (lo+(c.wrap (.one (Merge.child t l k r))).stop t.pos)) :
    Runs p pol q m 46 (chosen x root w s t.parent t.pos t.left) (post x root w outside (Merge.tree t c l k r) (h+2) lo m) := by
  obtain ⟨_,_,_,mem,ran,u,rfl,rfl,same,pair,extra⟩ := Split.split (pol:=pol) (m:=m) g.split full_ pick pool size stock
  subst mem
  obtain ⟨live,left,right,low,high⟩ := raised (l:=l) (k:=k) (r:=r) full_.pos
  have old := rise full_ pair extra
  have a := pair.left.hdr.count.trans full_.left
  have b := pair.right.hdr.count.trans full_.right
  rw [low,high] at range
  have lens : Binds v.toStore lo (t.tree c l k r).slots := old.slots ▸ order
  have choose := median g next pair.parent extra.pool (extra.edit.size ▸ size) (old.stock stock) lens
    live (by rw [left,a];decide) (by rw [right,b];decide) range
  rw [left] at choose
  intro frame
  refine At.call g.links.split (g.body.site 46) (changePages u (s.next w)) ran rfl (Resident.restore_three rfl) ?_
  refine (At.rebase choose rfl).weaken ?_
  rintro _ _ _ ⟨w',free,pos,z,rfl,rfl,rfl,child,res⟩
  exact ⟨w',free,pos,z,rfl,rfl,rfl,old.trans child,res⟩

end ViveProofs.Libraries.BTree.Insert
