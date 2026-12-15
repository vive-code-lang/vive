-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Cursor.Set.Visit
import ViveProofs.Libraries.BTree.Cursor.History

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor.Set

open Traversal
open BTree.Cursor (shifted rankAt shifted_next shifted_visit)

/-- The same set backs every visit, including the final close. -/
inductive History (v : Arena) (r : UInt64) (k : Nat) (p : Checked) (pol : RunPolicy)
    (get put : CheckedProc) (m : Memory) (start : Tape) : Nat → Tape → Prop where
  | nil : History v r k p pol get put m start 0 start
  | end_ (h : History v r k p pol get put m start j s)
      (at_ : rankAt v r k j = none)
      (ran : Returns p pol cost (Machine.frame get (Next.args v r s none)) m false (Next.args v r s none) m) :
      History v r k p pol get put m start (j+1) s
  | step (h : History v r k p pol get put m start j s)
      (at_ : rankAt v r k j = some i)
      (loan : Returns p pol cost (Machine.frame get (Next.args v r s none)) m true (Next.args v r t (some i)) m)
      (stored : Returns p pol fuel (Machine.frame put #[some (wrap (ticket v r t i)),none]) m true
        #[none,some (wrap (image v r t))] m) :
      History v r k p pol get put m start (j+1) t

theorem history (get : Next.Layout p q) (put : Put.Layout p w) (valid : Valid v)
    (unit_ : ∀ i, i < v.n → v.value i = .word 0) (ready : Current v r start k) (n : Nat) :
    ∃ t, History v r k p pol q w m start n t ∧ Current v r t (shifted v r k n) ∧ start.path.Same t.path := by
  induction n with
  | zero =>
    refine ⟨start,.nil,?_,.refl _⟩
    have bound : k ≤ v.n := ready.stack.bound
    simpa [BTree.Cursor.shifted,Nat.min_eq_right bound] using ready
  | succ n ih =>
    obtain ⟨s,h,pos,same⟩ := ih
    obtain ⟨_,_,_,mem,ran,t,rfl,rfl,e,advanced,kept,stable⟩ := Next.worker (m:=m) (pol:=pol) get pos
    subst mem
    rw [shifted_next] at advanced
    rw [shifted_visit] at ran stable
    cases at_ : rankAt v r k n with
    | none =>
      have eq := stable at_
      subst t
      rw [at_] at ran
      exact ⟨s,.end_ h at_ ran,advanced,same⟩
    | some i =>
      have live := (Traversal.live pos.stack.bound (shifted_visit.trans at_)).1
      obtain ⟨_,wrote⟩ := Put.worker (m:=m) (pol:=pol) put valid advanced live (unit_ i live)
      rw [at_] at ran
      exact ⟨t,.step h at_ ran wrote,advanced,same.trans kept⟩

end Mutable.Cursor.Set

end ViveProofs.Libraries.BTree
