-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Range.Both.Join

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Range

open Traversal

namespace Both

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {v : Arena} {l h : Mark v} {x : Interval} {z : Nat}
  (g : Layout p q v.projection) (tree : Shape v z) (cut : Window (some l) (some h) x)
include g tree cut

def init (l h : Mark v) (u : Bank) :=
  let vacant := ((((base l h u).set 8 none).set 9 none).set 10 none).set 11 none
  (vacant.put 19 0).put 20 1

private theorem begin_ (yes : compatible l h) (u : Bank) : PC p q pol m l h x z 10 (init l h u) := by
  obtain ⟨_,out,mid,ran,got⟩ := Seek.worker (m:=m) (pol:=pol) g.bound (l.query false) cut.front tree
  refine At.call g.seek (g.body.site 10) (fun b => (b.set 8 (out.map Tape.value)).set 9 (stored v 0 x.lo out))
    ran rfl (restore_pair rfl) ?_
  cases out with
  | none => exact At.finish (g.body.site 33) (args l h x none) rfl ⟨none,rfl,rfl,.accepted yes (miss got)⟩
  | some t =>
    obtain ⟨_,back,_,step,info⟩ := Seek.worker (m:=mid) (pol:=pol) g.bound (h.query true) cut.back tree
    refine At.call g.seek (g.body.site 11) (fun b => (b.set 10 (back.map Tape.value)).set 11 (stored v 1 x.hi back))
      step rfl (restore_pair rfl) ?_
    cases back with
    | none =>
      refine drop (g.body.site 32) t rfl ?_
      exact At.finish (g.body.site 33) (args l h x none) rfl ⟨none,rfl,rfl,.accepted yes (undo got info)⟩
    | some r =>
      exact At.rebase (Join.assemble (s:=⟨t,r⟩) g ⟨_,rfl,rfl,.accepted yes (done_ got info)⟩
        info.next.bound got.next.bound) rfl

private theorem invalid (no : compatible l h → v.n = 0) (u : Bank) : PC p q pol m l h x z 8 ((init l h u).set 7 none) := by
  obtain ⟨_,size⟩ := Length.count (p:=p) (m:=m) (pol:=pol) g.count v
  refine At.call g.len (g.body.site 8) (·.set 7 (reg v.n)) size rfl (restore_set rfl) ?_
  refine testZero (g.body.site 9) v.toStore.fit rfl ?_ ?_
  · intro nil_; exact At.rebase (begin_ g tree cut (.inl nil_)) rfl
  · intro nz; exact At.finish (g.body.site 33) (args l h x none) rfl ⟨none,rfl,rfl,.invalid fun bad => nz (no bad)⟩

private theorem guard_ (r : Rank v.order l.needle h.needle c) :
    PC p q pol m l h x z 4 ((init l h Bank.empty).put 6 c) := by
  refine At.eq (g.body.site 4) c rfl ?_ ?_
  · intro gt
    have no : compatible l h → v.n = 0 := by
      rintro (hz|⟨le,_⟩)
      · exact hz
      · exact (r.left.mpr le gt).elim
    exact At.rebase (invalid g tree cut no) rfl
  · intro le
    have order := r.left.mp le
    refine At.eq (g.body.site 5) c rfl ?_ ?_
    · intro eq
      refine At.zero (g.body.site 6) l.strict rfl ?_ ?_
      · intro ok; exact At.rebase (begin_ g tree cut (.inr ⟨order,.inr (.inl ok)⟩)) rfl
      · intro ln
        refine At.zero (g.body.site 7) h.strict rfl ?_ ?_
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
    let input := base l h Bank.empty
    have fresh : args l h x none ++ Array.replicate 15 none = packed 21 input := by
      apply initialSlots (n:=6) (args l h x none) input rfl _ 15
      intro i le
      simp [input,base,Bank.set,Bank.put,Bank.empty,show 0≠i by omega,show 1≠i by omega,
        show 2≠i by omega,show 3≠i by omega,show 4≠i by omega]
    refine Produces.start g.body (n:=21) (s:=input) ?_ fresh
    refine At.set (g.body.site 0) 0 rfl ?_
    refine At.set (g.body.site 1) 1 rfl ?_
    refine At.set (g.body.site 2) 1 rfl ?_
    refine At.call g.cmp (g.body.site 3) (·.put 6 r) cmp rfl (restore_set rfl) ?_
    exact guard_ g tree cut tag
  obtain ⟨cost,_,_,_,run_,out,rfl,rfl,post⟩ := proof
  exact ⟨cost,out,_,run_,post⟩

end Both

end Range

end ViveProofs.Libraries.BTree
