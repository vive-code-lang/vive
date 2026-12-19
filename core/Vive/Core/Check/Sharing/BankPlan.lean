-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.BankEffects
import Vive.Analysis.Reachable

/-! A cached bank plan is closed under forwarding even if the graph
    traversal stops at positions certified by a preceding call. -/
namespace Vive.Core.BankEffects

open Analysis.Reachable

abbrev Checks (next : Formal → Result (List Formal)) := {seen : Std.HashSet Formal // Closed next seen}

/-- The position belongs to a set closed under bank forwarding. -/
def Plan (p : Checked) (seed : Formal) :=
  ∃ seen : Checks (forwarding p.methods (index p.proceduresByName)), seed ∈ seen.val

/-- Share a prior plan or check the new positions reached by this input. -/
def request (next : Formal → Result (List Formal)) (seen : Checks next) (key : Formal) :
    Result {more : Checks next // key ∈ more.val} :=
  if hit : seen.val.contains key then .ok ⟨seen,Std.HashSet.mem_iff_contains.mpr hit⟩ else
  match run : extendFromRoots [key] next seen.val with
  | .error why => .error why
  | .ok last =>
    have ok := extendFromRoots_closed seen.property run
    .ok ⟨⟨last,ok.1⟩,Std.HashSet.mem_toList.mp (ok.2 List.mem_cons_self)⟩

end Vive.Core.BankEffects
