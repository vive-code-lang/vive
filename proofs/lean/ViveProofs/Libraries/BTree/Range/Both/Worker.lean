-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Both.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Both

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {l h : Mark v} {x : Interval} {z : Nat}
  (g : Layout p q v.projection) (tree : Shape v z) (cut : Window (some l) (some h) x)
include g tree cut

def init (l h : Mark v) (u : Bank) := ((base l h u).set 6 none).set 7 none

private theorem begin_ (yes : compatible l h) (u : Bank) : PC p q pol m l h x z 6 (init l h u) := by
  obtain ⟨_,out,mid,ran,got⟩ := Seek.worker (m:=m) (pol:=pol) g.lower (l.query false) cut.front tree
  refine At.write (g.body.site 6) 10 0 rfl ?_
  refine At.call g.low (g.body.site 7) (fun b => (b.set 6 (out.map Tape.value)).set 7 (stored v 0 x.lo out))
    ran rfl (by exact Nat.le_refl 6) (restore_pair (by simp) (by simp) rfl) ?_
  cases out with
  | none => exact At.finish (g.body.site 12) (args l h x none) rfl ⟨none,rfl,rfl,.accepted yes (miss got)⟩
  | some t =>
    obtain ⟨_,val,_,step,info⟩ := Upper.worker (a:=some h) g.upper tree cut.back got
    refine At.call g.high (g.body.site 8) (fun b => (b.set 6 none).set 5 (result v x val)) step rfl
      (by exact Nat.le_refl 6) (restore_pair (by simp) (by simp) rfl) ?_
    cases val with
    | none => exact At.finish (g.body.site 12) (args l h x none) rfl ⟨none,rfl,rfl,.accepted yes info⟩
    | some a => exact At.finish (g.body.site 9) (args l h x (some a)) rfl ⟨some a,rfl,rfl,.accepted yes info⟩

private theorem invalid (no : compatible l h → v.n = 0) (u : Bank) : PC p q pol m l h x z 10 ((init l h u).set 9 none) := by
  obtain ⟨_,size⟩ := Length.worker (m:=m) (pol:=pol) g.count v
  refine At.call g.len (g.body.site 10) (·.set 9 (reg v.n)) size rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
  refine testZero (g.body.site 11) v.toStore.fit rfl ?_ ?_
  · intro nil_; exact At.rebase (begin_ g tree cut (.inl nil_)) rfl
  · intro nz; exact At.finish (g.body.site 12) (args l h x none) rfl ⟨none,rfl,rfl,.invalid fun bad => nz (no bad)⟩

private theorem guard_ (r : Rank v.order l.needle h.needle c) :
    PC p q pol m l h x z 2 ((init l h Bank.empty).put 8 c) := by
  refine At.eq (g.body.site 2) c rfl ?_ ?_
  · intro gt
    have no : compatible l h → v.n = 0 := by
      rintro (hz|⟨le,_⟩)
      · exact hz
      · exact (r.left.mpr le gt).elim
    exact At.rebase (invalid g tree cut no) rfl
  · intro le
    have order := r.left.mp le
    refine At.eq (g.body.site 3) c rfl ?_ ?_
    · intro eq
      refine At.zero (g.body.site 4) l.strict rfl ?_ ?_
      · intro ok; exact At.rebase (begin_ g tree cut (.inr ⟨order,.inr (.inl ok)⟩)) rfl
      · intro ln
        refine At.zero (g.body.site 5) h.strict rfl ?_ ?_
        · intro ok; exact At.rebase (begin_ g tree cut (.inr ⟨order,.inr (.inr ok)⟩)) rfl
        · intro hn
          have no : compatible l h → v.n = 0 := by
            rintro (hz|⟨_,lt|ok|ok⟩)
            · exact hz
            · exact (lt (r.right.mp (by rw [eq]; decide))).elim
            · contradiction
            · contradiction
          exact At.rebase (invalid g tree cut no) rfl
    · intro ne
      have zero_ : c = 0 := by rcases r.values with a|b|e; exact a; contradiction; contradiction
      have lt : ¬v.order.le h.needle l.needle := fun h => r.right.mpr h zero_
      exact At.rebase (begin_ g tree cut (.inr ⟨order,.inl lt⟩)) rfl

theorem worker : ∃ cost s mem, Returns p pol cost (Machine.frame q (args l h x none)) m s.isSome (args l h x s) mem ∧
    Receipt l h x pol m (needed v z) s mem := by
  obtain ⟨_,r,cmp,tag⟩ := g.rank pol m _ _ l.valid h.valid
  have proof : Produces p pol (Machine.frame q (args l h x none)) m (post l h x pol m (needed v z)) := by
    refine Produces.start g.body (n:=11) (s:=init l h Bank.empty) ?_ rfl
    refine At.write (g.body.site 0) 8 1 rfl ?_
    refine At.call g.cmp (g.body.site 1) (·.put 8 r) cmp rfl (by exact Nat.le_refl 3) (restore_set (by simp) rfl) ?_
    exact guard_ g tree cut tag
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,_,run_,post⟩

end Both

end Range

end ViveProofs.Libraries.BTree
