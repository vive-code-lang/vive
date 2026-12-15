-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Changes
import ViveProofs.Libraries.BTree.Mutable.Cursor.Ticket
import ViveProofs.Libraries.BTree.Cursor.History

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable.Cursor

open Traversal Entry
open BTree.Cursor (shifted rankAt shifted_next shifted_visit unique)

def visited (v : Arena) (r : UInt64) (k j i : Nat) : Prop :=
  ∃ a, a < j ∧ rankAt v r k a = some i

private theorem successor (i : Nat) :
    visited v r k (j+1) i ↔ visited v r k j i ∨ rankAt v r k j = some i := by
  constructor
  · rintro ⟨a,lt,eq⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ lt) with h|rfl
    · exact .inl ⟨a,h,eq⟩
    · exact .inr eq
  · rintro (⟨a,lt,eq⟩|eq)
    · exact ⟨a,by omega,eq⟩
    · exact ⟨j,by omega,eq⟩

/-- Each successful step lends the original value and runs the matching
    visit close. Exhausted calls retain the same tree and path. -/
inductive History (v : Arena) (r : UInt64) (k : Nat) (f : Nat → Value) (p : Checked) (pol : RunPolicy)
    (get put : CheckedProc) (m : Memory) (start : Tape) : Nat → Arena → Tape → Prop where
  | nil : History v r k f p pol get put m start 0 v start
  | end_ (h : History v r k f p pol get put m start j u s)
      (at_ : rankAt v r k j = none)
      (ran : Returns p pol cost (Machine.frame get (Next.args u r s none)) m false (Next.args u r s none) m) :
      History v r k f p pol get put m start (j+1) u s
  | step (h : History v r k f p pol get put m start j u s)
      (at_ : rankAt v r k j = some i) (live : i < u.n) (same : u.key i = v.key i ∧ u.slot i = v.slot i)
      (loan : Returns p pol cost (Machine.frame get (Next.args u r s none)) m true
        #[none,some (ticket u r t i),some (v.value i)] m)
      (stored : Returns p pol fuel (Machine.frame put (Put.args u r t i (f i))) m true
        #[none,none,some (image (Replace.tree u i live (f i)) r t)] m) :
      History v r k f p pol get put m start (j+1) (Replace.tree u i live (f i)) t

theorem history (get : Next.Layout p q) (put : Put.Layout p w) (valid : Valid v)
    (ready : Current v r start k) (f : Nat → Value) (n : Nat) :
    ∃ u t, History v r k f p pol q w m start n u t ∧ Valid u ∧ Changes v u f (visited v r k n) ∧
      Current u r t (shifted v r k n) ∧ start.path.Same t.path := by
  induction n with
  | zero =>
    refine ⟨v,start,.nil,valid,.init (by simp [visited]),?_,.refl _⟩
    have bound : k ≤ v.n := ready.stack.bound
    simpa [BTree.Cursor.shifted,Nat.min_eq_right bound] using ready
  | succ n ih =>
    obtain ⟨u,s,h,ok,edits,pos,same⟩ := ih
    have picked : visit u r (shifted v r k n) = rankAt v r k n := by
      rw [← shifted_visit]
      simp only [visit,edits.count]
    have moved : after u r (shifted v r k n) = shifted v r k (n+1) := by
      rw [← shifted_next]
      simp only [after,visit,edits.count]
    obtain ⟨_,_,_,mem,ran,t,rfl,rfl,e,advanced,kept,stable⟩ := Next.worker (m:=m) (pol:=pol) get pos
    subst mem
    rw [moved] at advanced
    rw [picked] at ran stable
    cases at_ : rankAt v r k n with
    | none =>
      have eq := stable at_
      subst t
      rw [at_] at ran
      have empty := Changes.init (v:=u) (f:=f) (seen:=fun i => rankAt v r k n = some i) (by simp [at_])
      exact ⟨u,s,.end_ h at_ ran,ok,edits.join empty successor,advanced,same⟩
    | some i =>
      have live := (Traversal.live pos.stack.bound (picked.trans at_)).1
      obtain ⟨_,_,_,_,wrote,rfl,rfl,rfl,ok_,pos_⟩ := Put.worker (m:=m) (pol:=pol) put ok advanced live (f i)
      have untouched : ¬visited v r k n i := by
        rintro ⟨a,lt,eq⟩
        exact Nat.ne_of_lt lt (unique eq at_)
      simp only [at_,Option.isSome_some,Next.args,edits.original i untouched] at ran
      have eq := And.intro (congrFun edits.keys i) (congrFun edits.slots i)
      refine ⟨_,t,.step h at_ live eq ran wrote,ok_,edits.join (Changes.one live f) ?_,pos_,same.trans kept⟩
      intro j
      rw [successor,at_,Option.some.injEq]

end Mutable.Cursor

end ViveProofs.Libraries.BTree
