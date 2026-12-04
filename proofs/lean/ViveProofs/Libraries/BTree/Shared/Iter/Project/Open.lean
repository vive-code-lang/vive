-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Copy

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Project

abbrev openArgs (v : Arena) (s : Option Paths) := #[ref v.object,(Iter.result v (All.whole v) s).map wrap]
def args (v : Arena) (x : Interval) (s : Paths) (val : Option Value) := #[ref v.object,some (wrap (Iter.image v x s)),val]

namespace Open

def code (init : String) : List Instr :=
  [.step (.call init [] [0, 2] []) 1 3,
   .step (.pack 1 [2]) 2 2,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 1 (Create.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 0 code 1 (Create.inspect p)

theorem worker (g : Layout p q) (tree : Shape v z) :
    ∃ cost s mem, Returns p pol cost (Machine.frame q (openArgs v none)) m s.isSome (openArgs v s) mem ∧
      AcquiredBoth v (All.whole v) pol m (needed v z) s mem := by
  obtain ⟨_,s,mem,run_,receipt⟩ := Create.worker (m:=m) (pol:=pol) g.inner tree
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (openArgs v none)) m s.isSome (openArgs v s) mem := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=3) (s:=Bank.empty.set 0 (ref v.object)) ?_ rfl
    refine At.call g.target (g.body.site 0) (·.set 2 (Iter.result v (All.whole v) s)) run_ rfl
      (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    cases s with
    | none => exact At.finish (g.body.site 3) (openArgs v none) rfl ⟨rfl,rfl,rfl⟩
    | some t =>
      refine Records.pack (g.body.site 1) [Iter.image v (All.whole v) t] rfl ?_
      exact At.finish (g.body.site 2) (openArgs v (some t)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,ran⟩ := proof
  exact ⟨cost,s,mem,ran,receipt⟩

end Open

namespace New

def code (init : String) : List Instr :=
  [.step (.call init [] [0, 1] []) 1 2,
   .ret true,
   .ret false]

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q code 0 (Open.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 0 code 0 (Open.inspect p)

theorem worker (g : Layout p q) (tree : Shape v z) :
    ∃ cost s mem, Returns p pol cost (Machine.frame q (openArgs v none)) m s.isSome (openArgs v s) mem ∧
      AcquiredBoth v (All.whole v) pol m (needed v z) s mem := by
  obtain ⟨_,s,mem,run_,receipt⟩ := Open.worker (m:=m) (pol:=pol) g.inner tree
  have proof : ∃ cost, Returns p pol cost (Machine.frame q (openArgs v none)) m s.isSome (openArgs v s) mem := by
    apply StructuralKeys.Owned.returns
    refine Produces.start g.body (n:=2) (s:=Bank.empty.set 0 (ref v.object)) ?_ rfl
    refine At.call g.target (g.body.site 0) (·.set 1 ((Iter.result v (All.whole v) s).map wrap)) run_ rfl
      (by exact Nat.le_refl 2) (restore_set (by simp) rfl) ?_
    cases s with
    | none => exact At.finish (g.body.site 2) (openArgs v none) rfl ⟨rfl,rfl,rfl⟩
    | some t => exact At.finish (g.body.site 1) (openArgs v (some t)) rfl ⟨rfl,rfl,rfl⟩
  obtain ⟨cost,ran⟩ := proof
  exact ⟨cost,s,mem,ran,receipt⟩

end New

end Project

end Iter

end Shared

end ViveProofs.Libraries.BTree
