-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Relocate.Iterations
import ViveProofs.Renderer.Views.Relocate.Frozen
import Vive.C.Views.Relocate.WholeMove

/-! The memmove branch and its ordinary label sequence meet at the
    exit with the same last sample, counters and byte heap. -/
namespace ViveProofs.Renderer.Views.Relocate
open Vive Vive.C.Views Vive.C.Views.Relocate

open C.Views.Program (Passage)
variable {w : C.Views.Worker} {p : Whole} {c : Check w p.project} {s : C.Views.Slots} {j : Job} {m : Heap}
variable (a : Inputs c j s)
include a

private theorem publish (same : c.route.sample = p.sample) (b : UInt8) :
    p.publish j b w.vars s = some (board c s (frame j j.laps.toNat (wordValue b.toUInt64))) := by
  have all (t : Cells) :
      p.publish j b w.vars (board c s t) = some (board c s (frame j j.laps.toNat (wordValue b.toUInt64))) := by
    have rd := a.readSlot
    have wr := a.writeSlot
    have ln := a.lapsSlot
    have sm := a.sampleSlot
    simp only [Whole.project] at rd wr ln
    rw [same] at sm
    simp [Whole.publish,sm,rd,wr,ln,frame]
  have got := all (frame j 0 (previous c s))
  rw [a.initial] at got
  exact got

theorem finished (slots : c.route.sample = p.sample) (exit : c.route.exit = p.exit) (take : j.direct)
    (ready : Covered j.view base m) :
    ∃ target, p.finish j w s m = some target ∧
      Passage find C.Views.Packed.portable (p.project.lapSteps w*j.laps.toNat+1) (.go w ⟨p.project.fallback,s,m⟩ ks) (.go w target ks) := by
  obtain ⟨_,_,room⟩ := steady.mp take
  have le := Nat.le_refl j.laps.toNat
  obtain ⟨next,trace,_⟩ := reached room ready le
  obtain ⟨x,read,value⟩ := lastSample take trace
  have seq := completed (find:=find) (ks:=ks) a room trace value
  rw [exit] at seq
  exact ⟨_,by simp [Whole.finish,read,frozen take le,trace,publish a slots],seq⟩

end ViveProofs.Renderer.Views.Relocate
