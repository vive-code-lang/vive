-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Pages.Split.Edit

namespace ViveProofs.Libraries.BTree.Pages.Split

open Vive.Core Reference Library IndexedSort
open Resident.Stable (Indices)
variable {w v t : Indices} {x : Site} {p : Checked} {pol : RunPolicy} {q : CheckedProc} {m : Memory}

def opened (x : Site) (w t : Indices) (s : Supply) (b : Bank) :=
  (bank x t (s.next w) b).set 6 (reg x.right)

private def ready (x : Site) (w t : Indices) (s : Supply) (b : Bank) :=
  ((opened x w t s b).set 10 (reg (w.map x.parent))).set 11 (reg x.point)

private theorem write (g : Layout p q) (h : Room w x) (cp : sliced x w v) (gap : shifted x w v t) :
    ∀ b, At p pol q 20 12 m (ready x w t s b) (post x w s m) := by
  have edit := both h cp gap
  have left := edit.kept _ h.left (by simp [Ne.symm h.pl,h.lr])
  have := h.point
  have := h.root.size
  have := h.right.size
  have := h.left.size
  have := h.width
  have := edit.size
  let a := t.write (x.point+1) (w.map (x.left+5))
  let b := promote x w t
  have aSize : a.size=t.size := Indices.size_write
  have bSize : b.size=t.size := Indices.size_write.trans aSize
  intro frame
  refine At.bin (g.body.site 12) (add x.point 1) rfl ?_
  refine At.bin (g.body.site 13) (add x.left 5) rfl ?_
  refine Indices.load (g.body.site 14) t (i:=x.left+5) rfl rfl (by omega) (by omega) ?_
  rw [left _ (by omega) (by omega)]
  refine Indices.store (g.body.site 15) t (i:=x.point+1) (j:=w.map (x.left+5)) rfl rfl rfl (by omega) (by omega) ?_
  refine At.bin (g.body.site 16) (add x.point 11) rfl ?_
  refine Indices.store (g.body.site 17) a (i:=x.point+11) (j:=x.right) rfl rfl rfl (by omega) (by omega) ?_
  refine Indices.store (g.body.site 18) b (i:=x.left) (j:=4) rfl rfl rfl (by omega) (by omega) ?_
  refine Indices.store (g.body.site 19) (b.write x.left 4) (i:=x.right) (j:=4) rfl rfl rfl
    (by rw [Indices.size_write];omega) (by omega) ?_
  refine At.bin (g.body.site 20) (add (w.map x.parent) 1) rfl ?_
  refine Indices.store (g.body.site 21) ((b.write x.left 4).write x.right 4) (i:=x.parent) (j:=w.map x.parent+1)
    rfl rfl rfl (by simp only [Indices.size_write];omega) (by omega) ?_
  exact At.finish (g.body.site 22) (args x (finish x w t) (s.next w)) rfl ⟨_,rfl,rfl,rfl,v,t,cp,gap,rfl⟩

theorem move (g : Layout p q) (h : Room w x) (cp : sliced x w v) :
    ∀ b, At p pol q 20 6 m (opened x w v s b) (post x w s m) := by
  have edit := copyEdit h cp
  have old := edit.kept _ h.root (by simp [h.pr])
  have := h.root.size
  have := h.width
  have := h.bound
  have := h.low
  have := edit.size
  intro frame
  refine Indices.load (g.body.site 6) v (i:=x.parent) rfl rfl (by omega) (by omega) ?_
  rw [old _ (by omega) (by omega)]
  refine At.bin (g.body.site 7) (add x.parent x.pos) rfl ?_
  refine Resident.testEq (g.body.site 8) (i:=x.pos) rfl rfl (by omega) (w.sized x.parent) ?_ ?_
  · intro last
    have skip : shifted x w v v := by
      unfold shifted
      rw [last,Nat.sub_self]
      exact ⟨v,.empty _,.empty _⟩
    exact At.rebase (write (s:=s) g h cp skip) rfl
  intro _
  refine At.bin (g.body.site 9) (add x.point 1) rfl ?_
  refine At.bin (g.body.site 10) (IndexedSort.subtract h.low) rfl ?_
  have room : Fits v x.point (x.point+1) (w.map x.parent-x.pos) :=
    ⟨by omega,by unfold Site.point;omega,by unfold Site.point;omega⟩
  obtain ⟨_,_,_,_,ran,t,rfl,rfl,rfl,z⟩ := Shift.worker (m:=m) (pol:=pol) g.gap room
  refine At.call g.shift (g.body.site 11) (fun b => b.set 0 t.slot) ran rfl (restore_set rfl) ?_
  exact At.rebase (write (s:=s) g h cp z) rfl

end ViveProofs.Libraries.BTree.Pages.Split
