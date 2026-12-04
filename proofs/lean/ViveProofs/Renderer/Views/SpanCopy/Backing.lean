-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.SpanCopy.Bounds
import ViveProofs.Renderer.Views.Relocate.Backing

/-! Both descriptor spans remain live after every destination
    store, including a store into the source allocation itself. -/
namespace ViveProofs.Renderer.Views.SpanCopy
open Vive C.Views C.Views.SpanCopy

open Relocate (Covered)
variable {j : Job} {m out : Heap} {bases : Bool → Location}

abbrev Covers (j : Job) (bases : Bool → Location) (m : Heap) := ∀ d, Covered (j.side d).data (bases d) m

structure Visit (j : Job) (n : Nat) (m : Heap) (x : UInt8) (out : Heap) : Prop where
  read : j.src.data.load? m (j.src.pos (j.index n)) = some x
  write : j.dst.data.store? m (j.dst.pos (j.index n)) x = some out

theorem Covers.step (h : Covers j bases m) (fits : Room j n) (limit : i < n) :
    ∃ x out, Visit j i m x out ∧ Covers j bases out := by
  obtain ⟨byte,ok⟩ := (h false).load (fits.fits limit false)
  have bound := fits.fits limit true
  refine ⟨byte,_,⟨ok,(h true).store bound byte⟩,?_⟩
  intro d
  exact ⟨(h d).ptr,fun k fit => (live_after ((h true).lives _ bound)).mpr ((h d).lives k fit)⟩

theorem Visit.more (h : Visit j k tmp x out) (prev : j.history m k = some tmp) : j.history m (k+1) = some out := by
  simp [Job.history,prev,h.read,h.write]

theorem Covers.reached (h : Covers j bases m) (fits : Room j n) (end_ : k ≤ n) :
    ∃ after_, j.history m k = some after_ ∧ Covers j bases after_ := by
  induction k with
  | zero => exact ⟨m,rfl,h⟩
  | succ k ih =>
    obtain ⟨tmp,see,alive⟩ := ih (by omega)
    obtain ⟨_,out,visit_,left⟩ := alive.step fits (show k < n by omega)
    exact ⟨out,visit_.more see,left⟩

end ViveProofs.Renderer.Views.SpanCopy
