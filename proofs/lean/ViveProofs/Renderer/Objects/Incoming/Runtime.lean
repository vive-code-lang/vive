-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Objects.Slices
import Vive.Core.Native.ObjectC.Incoming.Storage

namespace ViveProofs.Renderer.Objects.Incoming
open Vive Core.Native.ObjectC.Incoming
open C.Objects.Machine (Datum)

def allocation : Datum → Datum
  | .loan p => .descriptor ⟨p.slot,p.off.toUInt64,p.length.toUInt64⟩
  | d => d

/-- The caller's allocation coordinate and the LP64 offset of a
    narrowed incoming slice are the output of the linked runtime
    implementation. Zero length uses its null pointer case. -/
theorem helper (h : C.Objects.Arrays.Helper.checked text) (m : Core.Reference.Memory) (v : C.Objects.View)
    (i n : UInt64) (stride : Nat) :
    (C.Objects.Arrays.Helper.invoke text (capture m v) i n stride).map (Option.map allocation) =
      some (C.Objects.Incoming.window v i n stride) := by
  rw [Arrays.linked h]
  simp only [C.Objects.Arrays.issued,capture,Option.map_some',C.Objects.Incoming.window]
  have val : v.length.toNat.toUInt64 = v.length := by simp
  simp only [val]
  split <;> first | rfl | split <;> simp [allocation,C.Objects.View.position]
  apply UInt64.toNat_inj.mp
  simp [UInt64.toNat_ofNat']

end ViveProofs.Renderer.Objects.Incoming
