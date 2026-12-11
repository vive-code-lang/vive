-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.RecordIndex
import Vive.Core.Requirements.Structural

namespace Vive.Core.Check

/-- Every previously admitted specialization and its reachable field types.
    Copy, forget and share inspect different permissions. -/
structure Derivations where
  duplicate : Std.HashSet Ty := {}
  forget : Std.HashSet Ty := {}
  share : Std.HashSet Ty := {}

/-- Preserve the first field type that refuses the requested permission. -/
@[inline] def Derivations.children (step : Ty → Option ParamStep) (t : Ty) :=
  (ParamStep.children step t).mapError fun _ => t.spelling

def Derivations.add (seen : Derivations) (index : RecordIndex rs) (use : ValueUse) (ty : Ty) :
    Except String Derivations := do
  let next := Derivations.children (use.step index.val)
  let advance := Analysis.Reachable.extendFromRoots [ty] next
  match use with
  | .duplicate => return {seen with duplicate := ← advance seen.duplicate}
  | .forget => return {seen with forget := ← advance seen.forget}
  | .share => return {seen with share := ← advance seen.share}

end Vive.Core.Check
