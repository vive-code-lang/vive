-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Mutable.Build

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Mutable

open Traversal Range Entry

namespace Open

def code (build : String) : List Instr :=
  [.step (.call build [] [0, 1] []) 1 2,
   .ret true,
   .ret false]

structure Layout (p : Checked) (q : CheckedProc) where
  build : Target p
  body : Body q (code build.name) 0
  buildJob : Build.Layout p build.proc

def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := do
  let build ← target p q 0
  let body ← body? q (code build.name) 0
  return ⟨build,body.down,
    ← Build.inspect p build.proc⟩

theorem worker (g : Layout p q) (tree : Shape v z) :
    ∃ fuel s mem, Returns p pol fuel (Machine.frame q (Build.args v none)) m s.isSome (Build.args v s) mem ∧
      AcquiredBoth v (Build.whole v) pol m (needed v z) s mem := by
  obtain ⟨_,s,mem,run_,receipt⟩ := Build.worker (pol:=pol) (m:=m) g.buildJob tree
  have result : ∃ n, Returns p pol n (Machine.frame q (Build.args v none)) m s.isSome (Build.args v s) mem := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (some v.object)) ?_ rfl
    cases s with
    | none =>
      refine At.call g.build (g.body.site 0) (·.set 0 (some v.object)) run_ rfl (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
      exact At.finish (g.body.site 2) (Build.args v none) rfl ⟨rfl,rfl,rfl⟩
    | some t =>
      let val := iterator v (Build.whole v) t
      refine At.call g.build (g.body.site 0) (fun u => (u.set 0 none).set 1 (some val)) run_ rfl
        (by exact Nat.le_refl 2) (restore_pair (by simp) (by simp) rfl) ?_
      exact At.finish (g.body.site 1) (Build.args v (some t)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,done_⟩ := result
  exact ⟨cost,s,mem,done_,receipt⟩

end Open

end Mutable

end ViveProofs.Libraries.BTree
