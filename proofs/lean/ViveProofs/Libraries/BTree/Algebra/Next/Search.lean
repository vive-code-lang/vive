-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Next.Code

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Next

open Relations.Merge (test)

def lhs (t : Trees) (w : Bool) (i : Nat) (a : Tape) (b : Arm) := State.mk (.probe w) (active t.a i a) b
def rhs (t : Trees) (a : Arm) (i : Nat) (b : Tape) := State.mk .right a (active t.b i b)

private theorem leftGood {t : Trees} (ok : Good t (lhs t w i a b)) (h : Prepared t.a 0 u j) :
    Good t (lhs t w j u b) := by
  refine ⟨Arm.good h,ok.cb,fun _ => rfl,ok.right,?_⟩
  cases w <;> exact ok.aux

theorem probeL (t : Trees) (g : Layout p q t.a.projection) (w : Bool) (valid : Good t (lhs t w i a b)) :
    PC p q pol m t (lhs t w i a b) (if w then 4 else 10) s := by
  let src := lhs t w i a b
  obtain ⟨_,j,u,hit,ran,ok,same,spec⟩ := Skew.worker (m:=m) (pol:=pol) t w g.probeJob valid.ca.1
  let dst := lhs t w j u b
  let out := hit.map Origin.left
  have put_ : q.code[if w then 4 else 10]? =
      some (.step (.set 9 (.lit (number w))) (if w then 5 else 11) (if w then 5 else 11)) := by
    cases w
    · exact g.body.site 10
    · exact g.body.site 4
  have call_ : q.code[if w then 5 else 11]? = some (.step (.call g.probe.name [] [0,1,4,9,7,3] []) 25 27) := by
    cases w
    · exact g.body.site 11
    · exact g.body.site 5
  refine At.write put_ 9 (number w) rfl ?_
  refine At.call g.probe call_ (fun z => ((z.set 4 (Side.own t.a j u)).set 7 (reg (count_ t.a j))).set 3 (Algebra.output t out)) ran rfl
    (by exact Nat.le_refl 6) (Resident.restore_three (by simp) (by simp) (by simp) (by cases hit <;> rfl)) ?_
  have next := finish (pol:=pol) (m:=m) (c:=src) g dst out (leftGood valid ok) ⟨same,.refl _⟩ spec
  rw [show out.isSome = hit.isSome by simp [out]] at next
  exact At.rebase next rfl

private theorem rightClaim {t : Trees} {ans : Option Nat} (step : Effect t.flip src dst (ans.map Origin.left)) :
    Effect t src dst (ans.map Origin.right) := by
  cases ans with
  | none => exact step
  | some j => exact ⟨step.1,by rw [Trees.same];exact step.2.1,step.2.2⟩

theorem probeR (t : Trees) (g : Layout p q t.a.projection) (valid : Good t (rhs t a i b)) :
    PC p q pol m t (rhs t a i b) 7 s := by
  let src := rhs t a i b
  have flip : Skew.Layout p g.probe.proc t.b.projection := t.order ▸ g.probeJob
  obtain ⟨_,j,u,hit,ran,ok,same,spec⟩ := Skew.worker (m:=m) (pol:=pol) t.flip true flip valid.cb.1
  let dst := rhs t a j u
  let out := hit.map Origin.right
  have good : Good t dst := ⟨valid.ca,Arm.good ok,valid.left,fun _ => rfl,True.intro⟩
  refine At.write (g.body.site 7) 9 1 rfl ?_
  refine At.call g.probe (g.body.site 8) (fun z => ((z.set 5 (Side.own t.b j u)).set 8 (reg (count_ t.b j))).set 3 (Algebra.output t out)) ran rfl
    (by exact Nat.le_refl 6) (Resident.restore_three (by simp) (by simp) (by simp) (by cases hit <;> rfl)) ?_
  have next := finish (pol:=pol) (m:=m) (c:=src) g dst out good ⟨.refl _,same⟩ (rightClaim spec)
  rw [show out.isSome = hit.isSome by simp [out]] at next
  exact At.rebase next rfl

end Next

end Algebra

end ViveProofs.Libraries.BTree
