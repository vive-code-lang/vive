-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.ObjectC.Buffers.Policy
import Vive.C.Resources.Growth.Cycle

namespace ViveProofs.Renderer.Objects.Buffers
open Vive C.Resources
open Growth (Reallocator plan vacant delivered)
open Core.Native.ObjectC.Buffers (Provision)
open Core.Reference (Memory)
variable {policy : Core.RunPolicy} {m : Memory} {a : Reallocator} {n w : UInt64}

/-- Publish precisely the capacity authorized by the source and
    release the pointer returned by the same allocation attempt. -/
theorem capacity (grow : Growth.checked header) (rt : Header.Checked header)
    (drop_ : Container.Body.parse text = some ⟨symbol,.buffer,invoke⟩) (wpos : 0 < w.toNat)
    (answer : Provision a policy m n w) (child : Growth.Child) :
    let ok := (Core.Reference.request policy m n.toNat).1
    Growth.cycle header text symbol a n w child = some
      ⟨if ok then some n else none,(plan a vacant n w).request,if ok then some ⟨delivered a n w,n.toNat⟩ else none⟩ := by
  rw [Growth.complete grow rt drop_ wpos child]
  have same := Core.Native.ObjectC.Buffers.status answer
  simp only [Growth.summary,same]
  split <;> rfl

end ViveProofs.Renderer.Objects.Buffers
