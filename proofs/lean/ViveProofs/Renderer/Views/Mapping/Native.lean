-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Copy.Native
import Vive.C.Views.Mapping.Fast

/-! A packed transfer that chose memcpy agrees with every final
    live byte of the supplied runtime helper. -/
namespace ViveProofs.Renderer.Views.Mapping
open Vive C.Views C.Views.Mapping
open Renderer.Copying.Allocations (Mirror)
variable {j : Job}

theorem native (ran : Shortcut.memcpy.perform p host j heap = some out) (code : C.Copying.Checked header)
    (initial : Mirror bases heap flat) :
    ∃ updated, (C.Copying.read header).map (·.bytes (2^64-1) j.count.toNat (j.input.address bases).toNat (j.output.address bases).toNat flat) =
      some updated ∧ Mirror bases out updated := by
  unfold Shortcut.perform at ran
  change (if _ then _ else _) = _ at ran
  split at ran
  · rename_i ok
    obtain ⟨state,bytes,rfl⟩ := Option.map_eq_some'.mp ran
    exact ByteCopy.copied bytes ok code initial
  · contradiction

end ViveProofs.Renderer.Views.Mapping
