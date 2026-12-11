-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Reachable.Fold
import Vive.Core.Result

/-! Reverse reachability over a finite list of dependency edges. -/
namespace Vive.Core

def Dependents.predecessors {α : Type} [BEq α] [Hashable α] (edges : List (α × α)) :
    Std.HashMap α (List α) :=
  edges.foldr (fun (caller,callee) index =>
    index.insert callee (caller :: index[callee]?.getD [])) {}

/-- Starting at the seeds, visit every vertex that depends on them.
    An edge (a,b) means a depends on b. -/
def dependents {α : Type} [BEq α] [Hashable α] [LawfulBEq α]
    (edges : List (α × α)) (seeds : List α) : Result (List α) :=
  if seeds.isEmpty then .ok [] else
    let back := Dependents.predecessors edges
    Analysis.Reachable.reachableFromRoots seeds fun n => .ok (back[n]?.getD [])

end Vive.Core
