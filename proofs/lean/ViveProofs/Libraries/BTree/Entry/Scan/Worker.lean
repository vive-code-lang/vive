-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Scan.Linear

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Scan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Needle v} {a l h : Nat} {t : Node v a l h} (g : Layout p q v.projection)
include g

theorem worker (range : Window x l h) (pos : Nat) (old : UInt64) :
    ∃ n b i hit, Returns p pol n (Machine.frame q (args x a pos old)) m b (args x a i hit) m ∧ Choice x t b i hit := by
  have proof : Produces p pol (Machine.frame q (args x a pos old)) m (post x t m) := by
    refine Produces.start g.body (n:=10) (s:=base x a pos old Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 4 0 rfl ?_
    refine v.load (g.body.site 1) t.base t.header rfl rfl ?_
    refine testZero (g.body.site 2) (Nat.lt_of_le_of_lt t.width (by decide)) rfl ?_ ?_
    · intro eq
      have no : Choice x t false 0 old := .child (Nat.zero_le _) (range.none_ eq)
      exact At.rebase (result (g.body.site 3) no) rfl
    intro pos_
    let j := t.count-1
    let hit := (v.slot (t.rank j)).toUInt64
    have live : 0 < t.count := by omega
    have last_ : j < t.count := by unfold j;omega
    have prime := t.points last_
    rw [show a+1+j=a+t.count by unfold j;omega] at prime
    obtain ⟨_,r,cmp,tag⟩ := RankKey.worker (pol:=pol) (m:=m) g.pickJob x.ready prime old 0
    refine At.compute (g.body.site 4) 7 (add a t.count) rfl ?_
    refine At.write (g.body.site 5) 8 0 rfl ?_
    refine At.call g.pick (g.body.site 6) (fun z => (z.put 5 hit).put 8 r) cmp rfl (by exact Nat.le_refl 6)
      (restore_pair (by simp) (by simp) rfl) ?_
    refine At.eq (g.body.site 7) r rfl ?_ ?_
    · intro yes
      have no : Choice x t false t.count hit := .child (Nat.le_refl _) (range.upperChild live (yes ▸ tag))
      refine At.write (g.body.site 8) 4 t.count.toUInt64 rfl ?_
      exact At.rebase (result (g.body.site 9) no) rfl
    intro ne
    have sub_ : t.count.toUInt64 - 1 = j.toUInt64 := Library.word_sub live
    refine At.compute (g.body.site 10) 6 sub_ rfl ?_
    refine At.eq (g.body.site 11) r rfl ?_ ?_
    · intro yes
      have found : Choice x t true j hit := .found last_ (x.toLookup.hit prime.rank (yes ▸ tag))
      refine At.write (g.body.site 12) 4 j.toUInt64 rfl ?_
      exact At.rebase (result (g.body.site 13) found) rfl
    intro ne'
    have eq : r = 2 := by rcases tag.values with h|h|h <;> first | contradiction | exact h
    exact At.rebase (search g 0 (Nat.zero_le _) live (range.first live (eq ▸ tag)) hit r) rfl
  obtain ⟨n,b,_,_,ran,i,hit,rfl,rfl,h⟩ := proof
  exact ⟨n,b,i,hit,ran,h⟩

theorem fresh (nil_ : v.nodes.size = 0) (pos : Nat) (hit : UInt64) :
    ∃ n, Returns p pol n (Machine.frame q (args x 0 pos hit)) m false (args x 0 0 hit) m := by
  apply StructuralKeys.Owned.returns
  refine Produces.start g.body (n:=10) (s:=base x 0 pos hit Bank.empty) ?_ rfl
  refine At.write (g.body.site 0) 4 0 rfl ?_
  refine v.eof (g.body.site 1) nil_ rfl rfl ?_
  exact At.finish (g.body.site 3) (args x 0 0 hit) rfl ⟨rfl,rfl,rfl⟩

end Scan

end Entry

end ViveProofs.Libraries.BTree
