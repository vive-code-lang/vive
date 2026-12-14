-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Algebra.Side.Key

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Algebra

open Traversal Relations

namespace Side

namespace Take

def code (get : String) : List Instr :=
  [.step (.borrow 4 0 ⟨true,[0]⟩) 1 1,
   .step (.unpack 1 [5]) 2 2,
   .step (.call get [] [4, 5, 3] []) 3 6,
   .step (.pack 1 [5]) 8 8,
   .step (.bin .sub 2 (.reg 2) (.lit 1)) 5 5,
   .ret true,
   .step (.pack 1 [5]) 9 9,
   .ret false,
   .step (.endLoans [4]) 4 4,
   .step (.endLoans [4]) 7 7]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 2 (Read.Layout p)
def inspect (p : Checked) (q : CheckedProc) := delegate p q 2 code 2 (Read.inspect p)

def args (v : Arena) (i : Nat) (s : Tape) (x : Option Value) := #[Shared.loan v,own v i s,reg (count_ v i),x]

theorem worker (g : Layout p q) (h : Prepared v 0 s i) (lt : i < v.n) :
    ∃ cost t, Returns p pol cost (Machine.frame q (args v i s none)) m true
      (args v (i+1) t (ref (v.key i))) m ∧ Prepared v 0 t (i+1) ∧ s.path.Same t.path := by
  obtain ⟨_,t,step,ok,same⟩ := Read.worker (pol:=pol) (m:=m) g.inner h lt
  have proof : ∃ n, Returns p pol n (Machine.frame q (args v i s none)) m true (args v (i+1) t (ref (v.key i))) m := by
    apply Produces.returns
    let init := ((Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)).set 2 (reg (count_ v i))
    refine Produces.start g.body (n:=6) (s:=init) ?_ rfl
    refine At.borrow (g.body.site 0) v.object rfl ?_
    refine Records.unpack (g.body.site 1) [path v i s] rfl ?_
    let next_ := path v (i+1) t
    refine At.call g.target (g.body.site 2) (fun u => (u.set 5 (some next_)).set 3 (ref (v.key i))) step rfl
      (restore_pair rfl) ?_
    refine Records.pack (g.body.site 3) [next_] rfl ?_
    refine At.clear (g.body.site 8) 4 rfl ?_
    refine At.bin (g.body.site 4) (decrement lt) rfl ?_
    exact At.finish (g.body.site 5) (args v (i+1) t (ref (v.key i))) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,t,ran,ok,same⟩

theorem spent (g : Layout p q) (h : Prepared v 0 s i) (stop : v.n ≤ i) :
    ∃ cost, Returns p pol cost (Machine.frame q (args v i s none)) m false (args v i s none) m := by
  obtain ⟨_,ran⟩ := Read.finished (m:=m) (pol:=pol) g.inner h stop
  apply Produces.returns
  let init := ((Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)).set 2 (reg (count_ v i))
  refine Produces.start g.body (n:=6) (s:=init) ?_ rfl
  refine At.borrow (g.body.site 0) v.object rfl ?_
  refine Records.unpack (g.body.site 1) [path v i s] rfl ?_
  refine At.call g.target (g.body.site 2) (·.set 3 none) ran rfl (restore_set rfl) ?_
  refine Records.pack (g.body.site 6) [path v i s] rfl ?_
  refine At.clear (g.body.site 9) 4 rfl ?_
  exact At.finish (g.body.site 7) (args v i s none) rfl ⟨rfl,rfl,rfl⟩

end Take

namespace Skip

def code (take : String) : List Instr :=
  [.step (.call take [] [0, 1, 2, 3] []) 3 2,
   .ret true,
   .ret false,
   .step (.endLoans [3]) 1 1]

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
    apply Produces.returns
    let b := ((Bank.empty.set 0 (Shared.loan v)).set 1 (own v i s)).set 2 (reg (count_ v i))
    refine Produces.start g.body (n:=4) (s:=b) ?_ rfl
    refine At.call g.take (g.body.site 0)
      (fun u => ((u.set 1 (own v (i+1) t)).set 2 (reg (count_ v (i+1)))).set 3 (ref (v.key i))) step rfl
      (Resident.restore_three rfl) ?_
    refine At.clear (g.body.site 3) 3 rfl ?_
    exact At.finish (g.body.site 1) (args v (i+1) t) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨_,ran⟩ := proof
  exact ⟨_,t,ran,ok,same⟩

end Skip

end Side

end Algebra

end ViveProofs.Libraries.BTree
