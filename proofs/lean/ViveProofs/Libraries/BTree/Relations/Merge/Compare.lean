-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Relations.Merge.Load

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Relations

open Traversal

namespace Merge

open Resident.Stable.Scratch (retire)

def Follow (p : Checked) (q : CheckedProc) (pol : RunPolicy) (m : Memory) (t : Trees) (w : Bool) (i j : Nat) :=
  i < t.a.n → j < t.b.n → Compare p q pol m t w (i+1) j ∧ Need p q pol m t w i (j+1) ∧ Need p q pol m t w (i+1) (j+1)

theorem test (site : q.code[pc]? = some (.step op y z)) (ok : Bool) (read_ : runOp pol (packed n s) m op = .ok ⟨ok,packed n s,m⟩)
    (next_ : At p pol q n (if ok then y else z) m s P) : At p pol q n pc m s P := At.advance site read_ next_

variable {p : Checked} {q : CheckedProc} {pol : RunPolicy} {m : Memory}
  {t : Trees} {w : Bool} {i j : Nat} {a b : Tape}
  (g : Layout p q t.a.projection) (ca : Prepared t.a 0 a (i+1)) (cb : Prepared t.b 0 b (j+1))

include g ca cb

/-- A smaller left head consumes only that head. Equality consumes both.
    Each step is valid for exactly one of disjointness and containment. -/
private theorem consume (equal : Bool)
    (go : if equal then Need p q pol m t w (i+1) (j+1) else Compare p q pol m t w (i+1) j)
    (eq : t.holds w i j ↔ w = equal ∧ t.holds w (i+1) (if equal then j+1 else j)) (s : Bank) :
    PC p q pol m t w i j a b 11 ((pair_ t w i j a b s).put 8 (number equal)) := by
  refine test (g.body.site 11) false (by cases equal <;> rfl) ?_
  refine At.clear (g.body.site 35) 6 rfl ?_
  refine At.branch (g.body.site 13) (w=equal) (by cases equal <;> cases w <;> rfl) ?_ ?_
  · intro expected
    have tail_ : t.holds w i j ↔ t.holds w (i+1) (if equal then j+1 else j) :=
      ⟨fun h => (eq.mp h).2,fun h => eq.mpr ⟨expected,h⟩⟩
    by_cases done_ : t.a.n ≤ i+1
    · obtain ⟨_,end_⟩ := Read.finished (m:=m) (pol:=pol) g.read_Job ca done_
      refine At.call g.read_ (g.body.site 18) (·.set 6 none) end_ rfl (restore_set rfl) ?_
      refine At.clear (g.body.site 37) 7 rfl ?_
      refine At.write (g.body.site 19) 3 1 rfl ?_
      have yes := tail_.mpr (Trees.empty done_)
      exact At.rebase (finish (g.body.site 20) (g.body.site 21) (g.body.site 22) (yes:=true)
        ⟨fun _ => yes,fun _ => rfl⟩ (i+1) (j+1)) rfl
    have lt := Nat.lt_of_not_ge done_
    obtain ⟨_,u,read_,next_,same⟩ := Read.worker (pol:=pol) (m:=m) g.read_Job ca lt
    let val := path t.a (i+1+1) u
    refine At.call g.read_ (g.body.site 18) (fun x => (x.set 4 (some val)).set 6 (ref (t.a.key (i+1)))) read_ rfl
      (restore_pair rfl) ?_
    subst w
    cases equal
    · refine test (g.body.site 23) false rfl (At.jump (g.body.site 25) ?_)
      refine At.weaken (At.rebase (go u b next_ cb) rfl) ?_
      exact fun _ _ _ => transport tail_ same (.refl _)
    · refine test (g.body.site 23) true rfl ?_
      refine At.clear (g.body.site 38) 7 rfl (At.jump (g.body.site 24) (At.jump (g.body.site 26) ?_))
      refine At.weaken (At.rebase (go u b next_ cb) rfl) ?_
      exact fun _ _ _ => transport tail_ same (.refl _)
  intro ne
  have no : ¬t.holds w i j := fun h => ne (eq.mp h).1
  refine At.clear (g.body.site 36) 7 rfl ?_
  refine At.write (g.body.site 14) 3 0 rfl ?_
  exact At.rebase (finish (g.body.site 15) (g.body.site 16) (g.body.site 17) (yes:=false)
    (by simp [answer,no]) (i+1) (j+1)) rfl

private theorem more (go : Need p q pol m t w i (j+1)) (cmp : t.tieRank i j 2) (s : Bank) :
    PC p q pol m t w i j a b 11 ((pair_ t w i j a b s).put 8 2) := by
  refine test (g.body.site 11) true rfl ?_
  refine At.clear (g.body.site 34) 7 rfl (At.jump (g.body.site 12) (At.jump (g.body.site 26) ?_))
  refine At.weaken (At.rebase (go a b ca cb) rfl) ?_
  exact fun _ _ _ => transport (Trees.greater cmp cb.bound) (.refl _) (.refl _)

omit ca cb in
theorem pairStep (next_ : Follow p q pol m t w i j) : Compare p q pol m t w i j := by
  intro a b ca cb s
  have l : i < t.a.n := ca.bound
  have r : j < t.b.n := cb.bound
  obtain ⟨left_,right_,move_⟩ := next_ l r
  obtain ⟨_,tag,ran,cmp⟩ := g.rankJob pol m _ (t.b.key j) (t.a.valid i l) (by rw [t.order];exact t.b.valid j r)
  refine At.set (g.body.site 9) 1 rfl ?_
  refine At.call g.rank (g.body.site 10) (·.put 8 tag) ran rfl (restore_set rfl) ?_
  rcases cmp.values with rfl|rfl|rfl
  · exact At.rebase (consume g ca cb false left_ (Trees.less cmp l)) rfl
  · exact At.rebase (consume g ca cb true move_ (Trees.both (Trees.equal_ cmp) l r)) rfl
  · exact At.rebase (more g ca cb right_ cmp) rfl

end Merge

end Relations

end ViveProofs.Libraries.BTree
