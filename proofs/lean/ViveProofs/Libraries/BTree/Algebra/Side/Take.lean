-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Key

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

namespace Take

def code (get : String) : List Instr :=
  [.step (.set 4 (.lit 1)) 1 1,
   .step (.call get [] [0, 1, 4, 3] []) 2 4,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 3 3,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  get : Target p
  body : Body q (code get.name) 1
  getJob : Key.Layout p get.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let get ← target p q 1
  let body ← body? q (code get.name) 1
  return ⟨get,body.down,
    ← Key.inspect p get.proc⟩

def args (v : Arena) (i : Nat) (s : Tape) (x : Option Value) := #[Shared.loan v,own v i s,reg (count_ v i),x]

theorem worker (g : Layout p q) (h : Prepared v 0 s i) (lt : i < v.n) :
    ∃ cost t, Returns p pol cost (Machine.frame q (args v i s none)) m true
      (args v (i+1) t (ref (v.key i))) m ∧ Prepared v 0 t (i+1) ∧ s.path.Same t.path := by
  obtain ⟨_,t,step,ok,same⟩ := Key.take (pol:=pol) (m:=m) g.getJob h lt
  have proof : ∃ n, Returns p pol n (Machine.frame q (args v i s none)) m true (args v (i+1) t (ref (v.key i))) m := by
    apply StructuralKeys.Owned.returns
    let b := ((Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)).set 2 (reg (count_ v i))
    refine Produces.start g.body (n:=5) (s:=b) ?_ rfl
    refine At.write (g.body.site 0) 4 1 rfl ?_
    refine At.call g.get (g.body.site 1) (fun u => (u.set 1 (own v (i+1) t)).set 3 (ref (v.key i))) step rfl
      (by exact Nat.le_refl 4) (restore_pair (by simp) (by simp) rfl) ?_
    refine At.compute (g.body.site 2) 2 (decrement lt) rfl ?_
    exact At.finish (g.body.site 3) (args v (i+1) t (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,t,ran,ok,same⟩

end Take

namespace Skip

def code (take : String) : List Instr :=
  [.step (.call take [] [0, 1, 2, 3] []) 3 2,
   .ret true,
   .ret false,
   .step (.endLoans [3]) 4 4,
   .jump 1]

structure Layout (p : Checked) (q : CheckedProc) where
  take : Target p
  body : Body q (code take.name) 1
  takeJob : Take.Layout p take.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let take ← target p q 0
  let body ← body? q (code take.name) 1
  return ⟨take,body.down,
    ← Take.inspect p take.proc⟩

def args (v : Arena) (i : Nat) (s : Tape) := #[Shared.loan v,own v i s,reg (count_ v i)]

theorem worker (g : Layout p q) (h : Prepared v 0 s i) (lt : i < v.n) :
    ∃ cost t, Returns p pol cost (Machine.frame q (args v i s)) m true (args v (i+1) t) m ∧
      Prepared v 0 t (i+1) ∧ s.path.Same t.path := by
  obtain ⟨_,t,step,ok,same⟩ := Take.worker (pol:=pol) (m:=m) g.takeJob h lt
  have proof : ∃ n, Returns p pol n (Machine.frame q (args v i s)) m true (args v (i+1) t) m := by
    apply StructuralKeys.Owned.returns
    let b := ((Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)).set 2 (reg (count_ v i))
    refine Produces.start g.body (n:=4) (s:=b) ?_ rfl
    refine At.call g.take (g.body.site 0)
      (fun u => ((u.set 1 (own v (i+1) t)).set 2 (reg (count_ v (i+1)))).set 3 (ref (v.key i))) step rfl
      (by exact Nat.le_refl 4) (Resident.restore_three (by simp) (by simp) (by simp) rfl) ?_
    refine At.clear (g.body.site 3) 3 rfl (At.jump (g.body.site 4) ?_)
    exact At.finish (g.body.site 1) (args v (i+1) t) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,t,ran,ok,same⟩

end Skip

end Side

end Algebra

end ViveProofs.Libraries.BTree
