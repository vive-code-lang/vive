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
    refine Produces.start g.body (n:=11) (s:=base x a pos old Bank.empty) ?_ rfl
    refine v.load (g.body.site 0) t.base t.header rfl rfl ?_
    refine testZero (g.body.site 1) (Nat.lt_of_le_of_lt t.width (by decide)) rfl ?_ ?_
    · intro eq
      have no : Choice x t false 0 old := .child (Nat.zero_le _) (range.none_ eq)
      rw [eq]
      exact At.rebase (result (g.body.site 2) no) rfl
    intro pos_
    let j := t.count-1
    let hit := (v.slot (t.rank j)).toUInt64
    have live : 0 < t.count := by omega
    have last_ : j < t.count := by unfold j;omega
    have prime := t.points last_
    rw [show a+1+j=a+t.count by unfold j;omega] at prime
    obtain ⟨_,r,cmp,tag⟩ := RankKey.worker (pol:=pol) (m:=m) g.pickJob x.ready prime old 0
    refine At.bin (g.body.site 3) (add a t.count) rfl ?_
    refine At.set (g.body.site 4) 0 rfl ?_
    refine At.call g.pick (g.body.site 5) (fun z => (z.put 5 hit).put 7 r) cmp rfl
      (restore_pair rfl) ?_
    refine At.eq (g.body.site 6) r rfl ?_ ?_
    · intro yes
      have no : Choice x t false t.count hit := .child (Nat.le_refl _) (range.upperChild live (yes ▸ tag))
      exact At.rebase (result (g.body.site 7) no) rfl
    intro ne
    have sub_ : t.count.toUInt64 - 1 = j.toUInt64 := Library.word_sub live
    refine At.bin (g.body.site 8) sub_ rfl ?_
    refine At.eq (g.body.site 9) r rfl ?_ ?_
    · intro yes
      have found : Choice x t true j hit := .found last_ (x.toLookup.hit prime.rank (yes ▸ tag))
      exact At.rebase (result (g.body.site 10) found) rfl
    intro ne'
    have eq : r = 2 := by rcases tag.values with h|h|h <;> first | contradiction | exact h
    obtain ⟨_,b,i,slot,ran,trace⟩ := Locate.worker (m:=m) (pol:=pol) (t:=t) (limit:=j)
      g.locateJob x.ready (Nat.le_of_lt last_) j hit
    have choice := choose live trace (range.first live (eq ▸ tag))
    refine At.set (g.body.site 11) j.toUInt64 rfl ?_
    refine At.call g.locate (g.body.site 12) (fun z => ((z.set 4 (reg i)).put 5 slot).put 9 (Locate.bit b))
      ran rfl (restore_three rfl) ?_
    refine At.write (g.body.site 13) 10 (Locate.bit b) rfl ?_
    cases b with
    | false =>
      refine At.test (g.body.site 14) false rfl ?_
      exact At.rebase (result (g.body.site 2) choice) rfl
    | true =>
      refine At.test (g.body.site 14) true rfl ?_
      exact At.rebase (result (g.body.site 15) choice) rfl
  obtain ⟨n,b,_,_,ran,i,hit,rfl,rfl,h⟩ := proof
  exact ⟨n,b,i,hit,ran,h⟩

end Scan

end Entry

end ViveProofs.Libraries.BTree
