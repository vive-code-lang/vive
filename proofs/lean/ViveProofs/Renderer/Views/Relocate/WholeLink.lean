-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Link
import ViveProofs.Renderer.Views.Relocate.Frozen

/-! The memmove branch implements a single snapshot of the source
    bytes. Its physical direction avoids all future input positions. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open Renderer.Copying.Allocations (Mirror)
open C.Copying.Ordered (Region)
variable {j : Job} {start k : Nat}

private theorem noDependence (safe : j.steady) : (j.region start k).independent := by
  right; right
  unfold Region.distance Job.region Job.low
  cases eq : j.down <;> simp [Job.steady,eq] at safe ⊢ <;> omega

theorem memmove (ready : j.direct) (have_ : Covered j.view base m) (initial : Mirror bases m flat) :
    ∃ sample, j.snapshot m j.laps.toNat = some sample ∧
      Mirror bases sample.heap ((arguments j bases j.laps.toNat).region.whole.snapshot flat) := by
  obtain ⟨order,nz,room⟩ := steady.mp ready
  obtain ⟨state,h,_⟩ := reached room have_ (Nat.le_refl _)
  obtain ⟨r,_⟩ := valid initial.toPlacement have_ room (Nat.le_refl _) nz
  refine ⟨state,by rwa [frozen ready (Nat.le_refl _)],?_⟩
  have observed := (walk (bases := bases) have_.ptr room (Nat.le_refl _) h (Nat.le_refl _)).effect initial
  rw [r,←Renderer.Copying.Ordered.independent (noDependence order) (Nat.mul_one _)]
  exact observed

end ViveProofs.Renderer.Views.Relocate
