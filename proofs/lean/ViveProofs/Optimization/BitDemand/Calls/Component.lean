-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.BitDemand.Calls.Network
import Vive.Analysis.Reachable.IndexedExact

namespace ViveProofs.Optimization.BitDemand.Calls
open Vive.Core
open Vive.Core.BitDemand.Calls

abbrev Path (e : Edges) (roots : List String) := Vive.Analysis.Reachable.Path e (· ∈ roots)

/-- Membership in the active set is exactly graph reachability from
a candidate containing a wide physical read. -/
theorem active_iff (g : Checked) (root : String) (wide : List CheckedProc) (n : String) :
    let net := network g root wide
    n ∈ net.active ↔ Path net.graph (starts net.workers wide) n := by
  let net := network g root wide
  exact Std.HashSet.mem_iff_contains.trans (Vive.Analysis.Reachable.visit_exact net.graph _ n)

end ViveProofs.Optimization.BitDemand.Calls
