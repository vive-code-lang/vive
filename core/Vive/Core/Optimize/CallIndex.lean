-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.Optimize.CallSummary
import Std.Data.TreeMap.Basic

namespace Vive.Core

/-- Formal positions whose word or descriptor survives the call on either exit. -/
abbrev InputPlan := Std.HashMap String (List Nat)

def InputPlan.writes (plan : InputPlan) (name : String) (args : List Nat) : List Nat :=
  let retained := plan.getD name []
  if retained.isEmpty then args else
    Analysis.Indexed.filterMap args fun i slot => if retained.contains i then none else some slot

/-- In callee-first order, a worker can look up earlier components.
    Share unchanged subtrees across the index snapshots retained by thunks. -/
abbrev CallIndex (α : Type) := Std.TreeMap String (Thunk α)

abbrev ReturnBounds.Index := CallIndex (Option ReturnBounds.Summary)

def ReturnBounds.Index.lookup (rows : Index) (name : String) (ok : Bool) : Row :=
  (rows[name]?.bind (·.get)).elim [] (·.atExit ok)

end Vive.Core
