-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Pointers
import Vive.C.Views.Packed.Memory
import ViveProofs.Renderer.ByteIO.Memory

/-! Each host implementation touches exactly the lanes of the chosen field. -/
namespace ViveProofs.Renderer.Views.Packed
open Vive.Core

open Vive Reference
open C.Views (Descriptor Location)
variable {d : Descriptor} {v : ByteView} {m : Memory} {i : UInt64} {skip : Nat} {l : ByteLayout}
variable (same : Encodes d v) (backed : Backed m v) (fits : i.toNat + skip + l.bytes ≤ v.length)
include same backed fits

theorem position : C.Views.Packed.position d m.regions i skip l =
    some ⟨v.region.stored?.get same.external,v.start + (i.toNat + skip)⟩ := by
  have width := (ByteIO.width l).1
  have hit : i.toNat < v.length := by omega
  obtain ⟨region,room,_⟩ := backed.live hit
  have enough : v.start + (i.toNat + skip) + l.bytes ≤ m.regions[v.region]!.size := by omega
  obtain ⟨r,a,b,rfl⟩ := same.stored
  change r < m.regions.size at region
  change a + (i.toNat + skip) + l.bytes ≤ m.regions[r]!.size at enough
  simp [ByteRegion.stored?,C.Views.Packed.position,same.position hit,Views.position,Location.plus,Nat.add_assoc,
    region,show a + (i.toNat + (skip + l.bytes)) ≤ m.regions[r]!.size by omega,guard]

theorem load (profile : C.ByteIO.Host) :
    C.Views.Packed.load profile d m.regions i skip l = some (v.wordAt m (i.toNat + skip) l) := by
  rw [C.Views.Packed.load,position same backed fits]
  obtain ⟨r,a,b,rfl⟩ := same.stored
  exact congrArg some (ByteIO.read_eq l profile ⟨.stored r,a,b⟩ m (i.toNat + skip))

theorem store (profile : C.ByteIO.Host) (w : UInt64) :
    C.Views.Packed.store profile d m.regions i skip l w =
      some (RepeatedStores.writeField v m (i.toNat + skip) w l).regions := by
  rw [C.Views.Packed.store,position same backed fits,ByteIO.write_eq]
  obtain ⟨r,a,b,rfl⟩ := same.stored
  exact congrArg (fun a : Memory => some a.regions) (ByteIO.field_eq m ⟨.stored r,a,b⟩ (i.toNat + skip) l w)

end ViveProofs.Renderer.Views.Packed
