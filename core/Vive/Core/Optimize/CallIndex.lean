-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed
import Vive.Core.Optimize.CallSummary
import Std.Data.TreeMap.Basic

namespace Vive.Core

/-- Formal positions whose word or descriptor survives the call on either exit. -/
abbrev InputPlan := Std.HashMap String (List Nat)

/-- Omit by formal position. Keep actuals in order, including any alias
    also passed in a position that the call may replace. -/
def InputPlan.writes (plan : InputPlan) (name : String) (args : List Nat) : List Nat :=
  let changed (kept : Nat → Bool) :=
    Analysis.Indexed.filterMap args fun i slot => if kept i then none else some slot
  match plan.getD name [] with
  | [] => args
  | [j] => changed (· == j)
  | retained =>
    let n := args.length
    if n ≤ 64 then
      let bits := retained.foldl (fun b i => if i < n then b ||| BitMask.wordBit i else b) (0 : UInt64)
      changed (BitMask.wordContains bits)
    else
      let mask := retained.foldl (fun b i => b.setIfInBounds i true) (Array.replicate n false)
      changed fun i => mask[i]?.getD false

/-- In callee-first order, a worker can look up earlier components.
    Share unchanged subtrees across the index snapshots retained by thunks. -/
abbrev CallIndex (α : Type) := Std.TreeMap String (Thunk α)

abbrev ReturnBounds.Index := CallIndex (Option ReturnBounds.Summary)

def ReturnBounds.Index.lookup (rows : Index) (name : String) (ok : Bool) : Row :=
  (rows[name]?.bind (·.get)).elim [] (·.atExit ok)

end Vive.Core
