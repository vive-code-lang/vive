-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Nominals
import Vive.Core.IR.Object.Selection
import Vive.Core.Typing.Objects

namespace Vive.Core.ObjectShape
open Result

private theorem find (same : Check.SameLookup rs ts) (n : String) :
    rs.find? (fun r => r.name == n) = ts.find? (fun r => r.name == n) := by
  simpa only [findDecl?_eq] using congrFun same n

theorem ofType_lookup (same : Check.SameLookup rs ts) : ofType rs = ofType ts := by
  delta ofType
  simp only [find same]

theorem elementLoan_lookup (same : Check.SameLookup rs ts) (actual formal : Ty) :
    actual.elementLoan? formal rs = actual.elementLoan? formal ts := by
  simp only [Ty.elementLoan?, ofType_lookup same]

theorem selectWindow_lookup (same : Check.SameLookup rs ts) : selectWindow rs = selectWindow ts := by
  unfold selectWindow
  simp only [find same,ofType_lookup same]

theorem selectWindow_route (built : selectWindow rs outer elem path = .ok pr) : pr.path = path := by
  suffices proof : Ensures (fun shape => shape.path = path) (selectWindow rs outer elem path) from (by unfold Ensures at proof; exact proof _ built)
  simp only [selectWindow]
  repeat' first | intro _ | simp only [ensures_bind,ensures_pure,ensures_throw] | rfl | contradiction | split

theorem selected (same : Check.SameLookup rs ts) (built : selectWindow rs outer elem path = .ok pr) :
    (selectWindow ts outer elem pr.path).toOption = some pr := by
  rw [selectWindow_route built,← selectWindow_lookup same,built]; rfl

theorem described (same : Check.SameLookup rs ts) (built : ofType rs elem = .ok shape) :
    describes ts shape elem :=
  ofType_describes ((congrFun (ofType_lookup same).symm elem).trans built)

end Vive.Core.ObjectShape
