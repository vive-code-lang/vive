-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Scan.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Scan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Needle v} {a l h : Nat} {t : Node v a l h} (g : Layout p q v.projection)
include g

theorem search (i : Nat) (le : i ≤ t.count-1) (nz : 0<t.count) (range : linear x t i) (prev order : UInt64) (s : Bank) :
    PC p q pol m x t 14 (midway x t i prev order s) := by
  have low : i<t.count := by omega
  have last_ : t.count-1 < UInt64.size := Nat.lt_trans (by omega) (Nat.lt_of_le_of_lt t.width (by decide))
  refine At.lt (g.body.site 14) (Nat.lt_of_le_of_lt le last_) last_ rfl rfl ?_ ?_
  · intro more
    obtain ⟨_,r,ran,tag⟩ := RankKey.worker (m:=m) (pol:=pol) g.pickJob x.ready (t.points low) prev order
    let hit := (v.slot (t.rank i)).toUInt64
    refine At.compute (g.body.site 15) 9 (inc a) rfl ?_
    refine At.compute (g.body.site 16) 7 (add (a+1) i) rfl ?_
    refine At.call g.pick (g.body.site 17) (fun z => (z.put 5 hit).put 8 r) ran rfl (by exact Nat.le_refl 6)
      (restore_pair (by simp) (by simp) rfl) ?_
    refine At.eq (g.body.site 18) r rfl ?_ ?_
    · intro eq
      refine At.compute (g.body.site 19) 4 (inc i) rfl (At.jump (g.body.site 20) ?_)
      exact At.rebase (search (i+1) more nz (Window.next_ range low (eq ▸ tag)) hit r) rfl
    · intro ne
      refine At.eq (g.body.site 21) r rfl ?_ ?_
      · intro eq
        have yes : Choice x t true i hit := .found low (x.toLookup.hit (t.points low).rank (eq ▸ tag))
        exact At.rebase (result (g.body.site 22) yes) rfl
      · intro ne'
        have eq : r = 2 := by rcases tag.values with eq|eq|eq <;> first | contradiction | exact eq
        have no : Choice x t false i hit := .child (Nat.le_of_lt low) (Window.lowerChild range low (eq ▸ tag))
        exact At.rebase (result (g.body.site 3) no) rfl
  · intro stop
    have no : Choice x t false i prev := .child (by omega) (Window.boundary range low (by omega))
    exact At.rebase (result (g.body.site 3) no) rfl
termination_by t.count-i


end Scan

end Entry

end ViveProofs.Libraries.BTree
