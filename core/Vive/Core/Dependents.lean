-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Tables
import Vive.Analysis.Reachable.Fold
import Vive.Analysis.Reachable.Indexed
import Vive.Core.Result

/-! Reverse reachability over a finite list of dependency edges. -/
namespace Vive.Core

def Dependents.predecessors {α : Type} [BEq α] [Hashable α] (edges : List (α × α)) :
    Std.HashMap α (List α) :=
  Analysis.groupRows edges Prod.swap

/-- Starting at the seeds, visit every vertex that depends on them.
    An edge (a,b) means a depends on b. -/
def dependents {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (edges : List (α × α)) (seeds : List α) : Result (List α) :=
  if seeds.isEmpty then .ok [] else
    let back := Dependents.predecessors edges
    Analysis.Reachable.reachableFromRoots seeds fun n => .ok (back[n]?.getD [])

/-- Compute only membership when the caller does not need discovery order. -/
@[inline] def Dependents.members {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (edges : List (α × α)) (seeds : List α) : Std.HashSet α :=
  if seeds.isEmpty then {} else Analysis.Reachable.visit (predecessors edges) {} seeds

end Vive.Core
