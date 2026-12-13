-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.BTree.Shared.Iter.Copy
import ViveProofs.Libraries.BTree.Shared.Set.Copy

namespace ViveProofs.Libraries.BTree

open Vive.Core Reference Library IndexedSort

namespace Shared

open Traversal Range

namespace Iter

namespace Set

abbrev openArgs (v : Arena) (s : Option Paths) := #[loan v,(Iter.result v (All.whole v) s).map wrap]
def args (v : Arena) (x : Interval) (s : Paths) (val : Option Value) := #[loan v,some (wrap (Iter.image v x s)),val]

namespace Open

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q (Lift.code 0) 2 (Create.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 1 (Lift.code 0) 2 (Create.inspect p)

theorem worker (g : Layout p q) (tree : Shape v z) :
    ∃ cost s mem, Returns p pol cost (Machine.frame q (openArgs v none)) m s.isSome (openArgs v s) mem ∧
      AcquiredBoth v (All.whole v) pol m (needed v z) s mem := by
  obtain ⟨_,s,_,run_,receipt⟩ := Create.worker (m:=m) (pol:=pol) g.inner tree
  have eq : (Iter.result v (All.whole v) s).isSome = s.isSome := by cases s <;> rfl
  rw [←eq] at run_
  obtain ⟨_,ran⟩ := Lift.lift (x:=.all) g.target g.body run_
  rw [eq] at ran
  exact ⟨_,s,_,ran,receipt⟩

end Open

namespace Clone

abbrev Layout (p : Checked) (q : CheckedProc) := Delegate p q SetCopy.code 3 (Copy.Layout p)
def inspect (p : Checked) (q : CheckedProc) : Option (Layout p q) := delegate p q 2 SetCopy.code 3 (Copy.inspect p)

theorem worker (g : Layout p q) (ready : Ready v x s) :
    ∃ cost t mem, Returns p pol cost (Machine.frame q (args v x s none)) m t.isSome
      (args v x s ((Iter.result v x t).map wrap)) mem ∧ Range.Clone.Response v x s pol m t mem := by
  obtain ⟨_,t,_,run_,receipt⟩ := Copy.worker (m:=m) (pol:=pol) g.inner ready
  have eq : (Iter.result v x t).isSome = t.isSome := by cases t <;> rfl
  rw [←eq] at run_
  obtain ⟨_,ran⟩ := SetCopy.lift v g.target g.body run_
  rw [eq] at ran
  exact ⟨_,t,_,ran,receipt⟩

end Clone

end Set

end Iter

end Shared

end ViveProofs.Libraries.BTree
