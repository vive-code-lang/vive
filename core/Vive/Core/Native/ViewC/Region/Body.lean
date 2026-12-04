-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Region.Matrix.Binding
import Vive.C.Views.Region.Routine

/-!
Each supported arithmetic routine contains an inner reduction. The verified Core cycle identifies its native provider and its argument slots.
-/

namespace Vive.Core.Native.ViewC.Region

open C.Views.Region (Routine)
open Reference.Ambient.Region (Plan Cycle)

def source : Routine → Plan
  | .reduce k => recipe k.data
  | .rows k => (Matrix.recipe k).inner

def Body (p : Checked) (q : CheckedProc) : Routine → Type
  | .reduce k => Accelerated p q k
  | .rows k => Reference.Ambient.Region.Matrix.Code (Matrix.recipe k) p q

def body? (p : Checked) (q : CheckedProc) : (r : Routine) → Option (Body p q r)
  | .reduce k => validate p q k
  | .rows k => Matrix.validate k p q

def cycle {r : Routine} (b : Body p q r) : Cycle (source r) p q :=
  match r with
  | .reduce _ => b.code.toCycle
  | .rows _ => b.cycle

theorem aligned {r : Routine} (b : Body p q r) : (source r).aligned q := by
  cases r with
  | reduce _ => exact b.code.aligned
  | rows _ => exact b.aligned

end Vive.Core.Native.ViewC.Region
