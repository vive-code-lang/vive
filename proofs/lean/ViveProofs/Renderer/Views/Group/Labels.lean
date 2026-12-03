-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Worker.Writes
import Vive.Core.Native.ViewC.Group.Image

/-! An executed local transfer can only jump to a label named by
    its C statement. The checked worker contains that destination. -/
namespace ViveProofs.Renderer.Views.Group
open Vive C.Views
open Core.Native.ViewC.Group (Member labeled)
variable {b : Block}

theorem startLabel (f : Member p texts) : labeled f 0 := by
  have initial := f.linked.1
  rw [f.layout.1] at initial
  exact initial

theorem nextLabel {f : Member p texts} (fetch : f.worker.fetch l = some b)
    (run_ : b.eval f.worker.vars slots heap = some (.running ⟨C.label k,out,after⟩)) : labeled f k := by
  obtain ⟨as,bs,list,_⟩ := List.lookup_eq_some_iff.mp fetch
  have row : (l,b) ∈ f.worker.blocks := by rw [list]; simp
  exact f.linked.2 _ row _ (Block.successor run_).1

end ViveProofs.Renderer.Views.Group
