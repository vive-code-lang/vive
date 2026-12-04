-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Scan.Shape
import Vive.Core.Native.ViewC.Group.Available

/-! A helper's callers restore its parameter prefix. The automatic
    slots skipped by memcmp fall outside that prefix. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views.Scan (Plan)
variable {p : Checked}

structure ScanCheck (f : Member p texts) (root : String) (t : Plan) (i j : Nat) where
  checked : C.Views.Scan.Inspection f.worker t
  start : checked.regs.index = i
  stop : checked.regs.stop = j
  called : f.proc.decl.name ≠ root
  left : Available f t.region.left
  right : Available f t.region.right

def scanCheck? (f : Member p texts) (root : String) (t : Plan) (i j : Nat) : Option (ScanCheck f root t i j) := do
  let c ← C.Views.Scan.inspect? f.worker t
  if ok : c.regs.index = i ∧ c.regs.stop = j ∧ f.proc.decl.name ≠ root then
    let a ← available? f t.region.left
    let b ← available? f t.region.right
    return ⟨c,ok.1,ok.2.1,ok.2.2,a.down,b.down⟩
  none

end Vive.Core.Native.ViewC.Group
