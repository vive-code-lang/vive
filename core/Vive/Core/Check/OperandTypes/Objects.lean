-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Nominals
import Vive.Core.Typing.Objects

namespace Vive.Core.ObjectShape
open Result

private theorem find (same : Check.SameLookup rs ts) (n : String) :
    rs.find? (fun r => r.name == n) = ts.find? (fun r => r.name == n) := by
  simpa only [findDecl?_eq] using congrFun same n

theorem ofType_lookup (same : Check.SameLookup rs ts) : ofType rs = ofType ts := by
  delta ofType
  simp only [find same]

theorem projection_lookup (same : Check.SameLookup rs ts) : projection rs = projection ts := by
  unfold projection
  simp only [find same,ofType_lookup same]

theorem projection_route (built : projection rs outer elem path = .ok pr) : pr.path = path := by
  suffices proof : Ensures (fun shape => shape.path = path) (projection rs outer elem path) from (by unfold Ensures at proof; exact proof _ built)
  simp only [projection]
  repeat' first | intro _ | simp only [ensures_bind,ensures_pure,ensures_throw] | rfl | contradiction | split

end Vive.Core.ObjectShape
