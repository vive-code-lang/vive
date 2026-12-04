-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Slices
import Vive.C.Objects.Incoming.Steps

namespace ViveProofs.Renderer.Objects.Incoming
open Vive

/-- The runtime helper supplies the descriptor for a selected
    interval of the caller's actual allocation. -/
theorem helper (h : C.Objects.Arrays.Helper.checked text) (v : C.Objects.View) (i n : UInt64) (stride : Nat) :
    C.Objects.Arrays.Helper.invokeDescriptor text v i n stride = some (C.Objects.Incoming.window v i n stride) := by
  rw [Arrays.linkedDescriptor h v 0,C.Objects.Incoming.representation]

end ViveProofs.Renderer.Objects.Incoming
