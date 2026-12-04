-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Packed.Memory

/-! The selected native copy has the same values, heap edits and failure behavior as portable lanes. -/
namespace ViveProofs.Renderer.Views.Packed
open Vive.Core

open Vive
open C.Views (Packed)
variable (host : C.ByteIO.Host)

private theorem location (p : C.Views.Location) (m : C.Views.Heap) (l : ByteLayout) :
    (C.ByteIO.layout l).read host (fun k => m[p.region]![p.offset + k]!) =
      (C.ByteIO.layout l).read Packed.portable (fun k => m[p.region]![p.offset + k]!) := by
  let v : Reference.ByteView := ⟨p.region,p.offset,l.bytes⟩
  let mem : Reference.Memory := {regions := m}
  exact (ByteIO.read_eq l host v mem 0).trans (ByteIO.read_eq l Packed.portable v mem 0).symm

theorem reads (d m i skip l) : C.Views.Packed.load host d m i skip l = C.Views.Packed.load Packed.portable d m i skip l := by
  unfold C.Views.Packed.load
  cases C.Views.Packed.position d m i skip l with
  | none => rfl
  | some p => exact congrArg some (location host p m l)

theorem writes (d m i skip l v) :
    C.Views.Packed.store host d m i skip l v = C.Views.Packed.store Packed.portable d m i skip l v := by
  simp only [C.Views.Packed.store,ByteIO.write_eq]

end ViveProofs.Renderer.Views.Packed
