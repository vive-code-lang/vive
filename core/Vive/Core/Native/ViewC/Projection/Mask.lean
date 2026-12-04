-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Variables
import Vive.Core.WordDemand

/-! The declared type of each physical cell determines its word mask.
    Positions omitted from the parsed worker have a full logical word. -/
namespace Vive.Core.Native.ViewC.Projection
open C.Views (Vars)
open WordDemand (Mask narrow)

def mask (vars : Vars) : Mask := vars.toArray.map (·.word32)

@[simp] theorem width (vars : Vars) (i : Nat) : narrow (mask vars) i = C.Views.word32 vars i := by
  simp [narrow,mask,C.Views.word32]
  cases vars[i]? <;> rfl

end Vive.Core.Native.ViewC.Projection
