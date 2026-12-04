-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Positions
import ViveProofs.Renderer.Views.Aliases

/-! The fitted prefix can read and write every visited location,
    including bytes in a shared allocation that were updated by a
    preceding iteration. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

structure Covered (v : Descriptor) (base : Location) (m : Heap) : Prop where
  ptr : v.data = some base
  lives : ∀ i < v.len.toNat, (base.plus i).live m

variable {v : Descriptor} {base : Location} {m : Heap} {j : Job} {i : UInt64}

theorem Covered.at_ (h : Covered v base m) : v.at? i = some (base.plus i.toNat) := by
  simp [Descriptor.at?,h.ptr]

theorem Covered.load (h : Covered v base m) (fit : i.toNat < v.len.toNat) :
    ∃ b, v.load? m i = some b := by
  rw [Descriptor.load?,h.at_,Option.some_bind,Location.load?,if_pos (h.lives _ fit)]
  exact ⟨_,rfl⟩

theorem Covered.store (h : Covered v base m) (fit : i.toNat < v.len.toNat) (b : UInt8) :
    v.store? m i b = some ((base.plus i.toNat).put m b) := by
  rw [Descriptor.store?,h.at_,Option.some_bind,Location.store?,if_pos (h.lives _ fit)]

theorem Covered.after (h : Covered v base m) (fit : i.toNat < v.len.toNat) (b : UInt8) :
    Covered v base ((base.plus i.toNat).put m b) :=
  ⟨h.ptr,fun x ok => (live_after (h.lives _ fit)).mpr (h.lives x ok)⟩

theorem history_step (before : j.history m k = some sample) (load : j.view.load? sample.heap (j.address j.src k) = some x)
    (store : j.view.store? sample.heap (j.address j.dst k) x = some out) :
    j.history m (k+1) = some ⟨out,some x⟩ := by simp [Job.history,before,load,store]

theorem step (room : Room j) (h : Covered j.view base m) (i : k < j.laps.toNat) :
    ∃ x out, j.view.load? m (j.address j.src k) = some x ∧ j.view.store? m (j.address j.dst k) x = some out ∧
      Covered j.view base out := by
  obtain ⟨x,read⟩ := h.load (within room.src i)
  have bound := within room.dst i
  exact ⟨x,_,read,h.store bound x,h.after bound x⟩

theorem reached (room : Room j) (view : Covered j.view base m) (le : k ≤ j.laps.toNat) :
    ∃ s, j.history m k = some s ∧ Covered j.view base s.heap := by
  induction k with
  | zero => exact ⟨⟨m,none⟩,rfl,view⟩
  | succ k ih =>
    obtain ⟨s,before,h⟩ := ih (by omega)
    obtain ⟨x,_,load,store,valid⟩ := step room h (show k < j.laps.toNat by omega)
    exact ⟨_,history_step before load store,valid⟩

end ViveProofs.Renderer.Views.Relocate
