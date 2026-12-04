-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.ABI.Resources.Threaded.Calls
import Vive.Core.Native.Resources.Threaded.Certificate
import Vive.C.Resources.Threaded.Execution
import ViveProofs.ABI.Resources.Execution

/-! The typed body and every verified recursive return implement
release of the child values represented at the supplied depth. -/
namespace ViveProofs.ABI.Resources.Threaded

open Vive.C.Resources
open Vive.C.Resources.Threaded (Symbols Frame execute call prepared)
open Vive.Core.Native.Resources.Threaded (Checked)

def symbols (layout : Vive.Core.Native.Layout) (ty : Vive.Core.Ty) : Symbols :=
  ⟨Vive.Core.Native.RecursiveDrop.walkName layout,layout.ctype ty,layout.dropName ty⟩

theorem step (ok : Checked r rs l ty) (where_ : Frame)
    (h : RepresentsIn ok.image.family depth ok.shape x v) :
    execute r retire where_ (symbols l ty) depth x = some (x.cleared,x.trace) := by
  have closed := ok.image.closed
  rw [←prepared ok.image.built] at closed
  have link := calls ok.image.system closed ok.image.aligned where_.layout where_.locations depth
  unfold execute symbols
  rw [ok.image.issued]
  change (Vive.C.Resources.Threaded.prepare ok.image.program r).bind _ = _
  rw [ok.image.built]
  change ((ok.image.program.active r).plan (l.ctype ty) (l.dropName ty)).bind _ = _
  rw [ok.destructor]
  change ok.shape.plan.follow retire (call ok.image.system retire _ _ depth _) x = _
  rw [link]
  exact h.performs

end ViveProofs.ABI.Resources.Threaded
