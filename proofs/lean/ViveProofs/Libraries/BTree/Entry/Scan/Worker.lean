-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Entry.Scan.Linear

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Entry

namespace Scan

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {x : Needle v} {a l h : Nat} {t : Node v a l h} (g : Layout p q v.projection)
include g

private theorem prefix_ (fits : width ≤ t.count) (range : span x t 0 width) (s : Bank) :
    PC p q pol m x t 14 (((base x a width none s).set 10 none).set 11 none) := by
  obtain ⟨_,i,slot,ran,trace⟩ := Locate.worker (m:=m) (pol:=pol) g.locateJob x.ready fits
  have choice := choose fits trace range
  refine At.call g.locate (g.body.site 14) (fun z => (z.set 10 (reg i)).put 11 (Locate.bit slot.isSome))
    ran rfl (restore_pair rfl) ?_
  refine At.set (g.body.site 15) i.toUInt64 rfl ?_
  refine At.write (g.body.site 16) 12 (Locate.bit slot.isSome) rfl ?_
  cases choice with
  | child edge win =>
    refine At.test (g.body.site 17) false rfl ?_
    exact At.rebase (result (.child edge win) (g.body.site 3)) rfl
  | found inNode same =>
    refine At.test (g.body.site 17) true rfl ?_
    refine At.bin (g.body.site 18) (inc a) rfl ?_
    refine At.bin (g.body.site 19) (add (a+1) i) rfl ?_
    have atKey := t.points inNode
    refine v.load (g.body.site 20) atKey.inside atKey.equal rfl rfl ?_
    exact At.rebase (result (.found inNode same) (g.body.site 21)) rfl

theorem worker (range : Window x l h) (pos : Nat) :
    ∃ (n i : Nat) (hit : Option UInt64), Returns p pol n (Machine.frame q (args x a pos none)) m hit.isSome
      (args x a i hit) m ∧ Choice x t i hit := by
  have proof : Produces p pol (Machine.frame q (args x a pos none)) m (post x t m) := by
    refine Produces.start g.body (n:=15) (s:=base x a pos none Bank.empty) ?_ rfl
    have full := range.full (t:=t)
    refine At.set (g.body.site 0) pos.toUInt64 rfl ?_
    refine v.load (g.body.site 1) t.base t.header rfl rfl ?_
    refine testZero (g.body.site 2) (Nat.lt_of_le_of_lt t.width (by decide)) rfl ?_ ?_
    · intro eq
      have no : Choice x t 0 none := .child (Nat.zero_le _) (eq ▸ full)
      rw [eq]
      exact At.rebase (result no (g.body.site 3)) rfl
    intro pos_
    refine At.zero (g.body.site 4) pos.toUInt64 rfl ?_ ?_
    · intro _
      exact At.rebase (prefix_ g (Nat.le_refl _) full) rfl
    intro _
    let j := t.count-1
    let hit := (v.slot (t.rank j)).toUInt64
    have live : 0 < t.count := by omega
    have last_ : j < t.count := by unfold j;omega
    have prime := t.points last_
    rw [show a+1+j=a+t.count by unfold j;omega] at prime
    obtain ⟨_,r,cmp,tag⟩ := RankKey.worker (pol:=pol) (m:=m) g.pickJob x.ready prime.rank
    refine At.bin (g.body.site 5) (add a t.count) rfl ?_
    refine v.load (g.body.site 6) prime.inside prime.equal rfl rfl ?_
    refine At.call g.pick (g.body.site 7) (·.put 9 r) cmp rfl (restore_set rfl) ?_
    refine At.eq (g.body.site 8) r rfl ?_ ?_
    · intro yes
      have right := Window.moveRight full last_ (yes ▸ tag)
      rw [show j+1=t.count by unfold j;omega] at right
      have no : Choice x t t.count none := .child (Nat.le_refl _) right
      exact At.rebase (result no (g.body.site 9)) rfl
    intro ne
    have sub_ : t.count.toUInt64 - 1 = j.toUInt64 := Library.word_sub live
    refine At.bin (g.body.site 10) sub_ rfl ?_
    refine At.eq (g.body.site 11) r rfl ?_ ?_
    · intro yes
      have found : Choice x t j (some hit) := .found last_ (x.toLookup.hit prime.rank (yes ▸ tag))
      refine At.set (g.body.site 12) hit rfl ?_
      exact At.rebase (result found (g.body.site 13)) rfl
    intro ne'
    have eq : r = 2 := by rcases tag.values with h|h|h <;> first | contradiction | exact h
    exact At.rebase (prefix_ g (Nat.le_of_lt last_) (Window.stayLeft full last_ (eq ▸ tag))) rfl
  obtain ⟨n,_,_,_,ran,i,hit,rfl,rfl,rfl,h⟩ := proof
  exact ⟨n,i,hit,ran,h⟩

end Scan

end Entry

end ViveProofs.Libraries.BTree
