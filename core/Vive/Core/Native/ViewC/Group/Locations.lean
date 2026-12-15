-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ViewC.Group.Routing

/-! All retained labels of a source PC, including physical copies
    within a loop. -/
namespace Vive.Core.Native.ViewC.Group
open C.Views (Block)
variable {p : Checked} {texts : List String}

/-- Check ordinary labels before certifying additional loop entries. -/
def locations (f : Member p texts) :=
  let extra := C.Views.Control.copies f.worker
  let pcs := List.range f.proc.code.size
  let main := pcs.filterMap fun pc => if (f.lookup (C.label pc)).val.isSome then some (pc,C.label pc) else none
  main ++ pcs.flatMap (fun pc => (C.Views.Control.labels extra pc).map (pc,·))

def plain (b : Block) := !(b matches .calculation (.batch _) | .seeking _ | .spanCopy _ | .prefixScan _ | .lanes _ | .scan _ | .mapping _ | .affine _ | .rectangle _ | .fill _ | .preheader _ | .opening _ | .mark _ | .relocate _ | .memmove _ | .counted _ | .tiled _)

variable {f : Member p texts}

theorem attached (site : f.proc.code[pc]? = some ins) (live : C.Views.Control.Attached f.worker loc pc) :
    (pc,loc) ∈ locations f := by
  have here := List.mem_range.mpr (Array.getElem?_eq_some_iff.mp site).1
  cases live.labels with
  | inl e =>
    subst loc
    exact List.mem_append_left _ (List.mem_filterMap.mpr ⟨pc,here,by simp [← (f.lookup _).property,live.present]⟩)
  | inr h => exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨pc,here,List.mem_map.mpr ⟨loc,h,rfl⟩⟩)

end Vive.Core.Native.ViewC.Group
