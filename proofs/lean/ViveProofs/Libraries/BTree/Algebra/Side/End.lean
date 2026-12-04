-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Take

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

theorem Key.spent (g : Key.Layout p q) (h : Prepared v 0 s i) (stop : v.n ≤ i) :
    ∃ cost out, Returns p pol cost (Machine.frame q (Key.args v i s true none)) m false (Key.args v i out true none) m ∧
      Prepared v 0 out i ∧ s.path.Same out.path := by
  obtain ⟨n,_,_,_,ran,t,rfl,rfl,rfl,ok,same,_⟩ := Key.worker (m:=m) (pol:=pol) g h true
  have no : visit v 0 i = none := by simp [visit,show ¬i<v.n by omega]
  have eq : successor v i true = i := by simp [successor,after,no]
  rw [eq] at ran ok
  simp only [key,no] at ran
  exact ⟨n,t,ran,ok,same⟩

theorem Take.spent (g : Take.Layout p q) (h : Prepared v 0 s i) (stop : v.n ≤ i) :
    ∃ cost out, Returns p pol cost (Machine.frame q (Take.args v i s none)) m false (Take.args v i out none) m ∧
      Prepared v 0 out i ∧ s.path.Same out.path := by
  obtain ⟨_,t,ran,ok,same⟩ := Key.spent (m:=m) (pol:=pol) g.getJob h stop
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (Take.args v i s none)) m false (Take.args v i t none) m := by
    apply StructuralKeys.Owned.returns
    let b := ((Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)).set 2 (reg (count_ v i))
    refine Produces.start g.body (n:=5) (s:=b) ?_ rfl
    refine At.write (g.body.site 0) 4 1 rfl ?_
    refine At.call g.get (g.body.site 1) (·.set 1 (own v i t)) ran rfl (by exact Nat.le_refl 4) (restore_set (by simp) rfl) ?_
    exact At.finish (g.body.site 4) (Take.args v i t none) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,ran⟩ := proof
  exact ⟨cost,t,ran,ok,same⟩

end Side

end Algebra

end ViveProofs.Libraries.BTree
