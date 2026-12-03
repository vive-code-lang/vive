-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Writes
import Vive.Core.Native.ViewC.Group.Image

/-! An executed local transfer can only jump to a label named by
    its C statement. The checked worker contains that destination. -/
namespace ViveProofs.Renderer.Views.Group
open Vive C.Views
open Core.Native.ViewC.Group (Member)
variable {b : Block}

theorem startLabel (f : Member p texts) : Control.Attached f.worker f.worker.entry 0 :=
  ⟨f.layout.1,f.linked.1⟩

theorem nextLabel {f : Member p texts} (fetch : f.worker.fetch l = some b)
    (run_ : b.eval f.worker.vars slots heap = some (.running ⟨loc,out,after⟩)) (mark : Control.name loc = C.label k) : Control.Attached f.worker loc k := by
  obtain ⟨as,bs,list,_⟩ := List.lookup_eq_some_iff.mp fetch
  have row : (l,b) ∈ f.worker.blocks := by rw [list]; simp
  exact ⟨mark,f.linked.2 _ row _ (Block.successor run_).1⟩

end ViveProofs.Renderer.Views.Group
