-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Renderer.Views.Control

/-! A matched byte worker returns the same status and shared memory
    as the selected procedure. Every live logical slot has the same
    value in its corresponding C declaration. -/
namespace ViveProofs.Renderer.Views
open Vive Vive.Core Reference Native
open C.Views (Worker)
variable {w : Worker} {m after : Memory} {s output : Slots} {c : C.Views.Slots}

def Agreement (w : Worker) (m : Memory) (ok : Bool) (output : Slots) (after : Memory) (run : C.Views.Status) :=
  ∃ out, run = .returned ok out after.regions ∧ Storage w.vars.length after output out ∧ PossiblyWritten m after

theorem execute (fit : ViewC.Fits q w) (h : Storage w.vars.length m s c)
    (ran : Machine.exec p policy fuel ⟨q,pc,s⟩ [] m = .ok (.returned ok output,after)) :
    Agreement w m ok output after (C.Views.run w fuel ⟨C.label pc,c,m.regions⟩) := by
  induction fuel generalizing pc s c m with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨next,go,ret⟩ := Result.bind_ok ran
    have step := corresponding fit h go
    cases next with
    | stop result final =>
      cases ret
      obtain ⟨rfl,rfl,step⟩ := step
      rw [C.Views.run,step]
      exact ⟨c,rfl,h,.refl⟩
    | next frame stack final =>
      cases frame
      obtain ⟨rfl,rfl,d,step,state,edit⟩ := step
      rw [C.Views.run,step]
      obtain ⟨returned,done,exit,writes⟩ := ih state ret
      exact ⟨returned,done,exit,(edit.bytes.weaken (fun _ _ _ => True.intro)).trans writes⟩

theorem entry (fit : ViewC.Fits q w) (h : Storage w.params.length m s c)
    (ran : Machine.exec p policy fuel (Machine.frame q s) [] m = .ok (.returned ok output,after)) :
    Agreement w m ok output after (C.Views.run w fuel (C.Views.initial w c m.regions)) := by
  have init := h.inherit.enter fit.entry.2.2.2.1
  rw [←List.length_append] at init
  rw [C.Views.initial,fit.entry.1]
  exact execute fit init ran

theorem worker (im : ViewC.Image graph name symbol unit) (h : Storage im.definition.worker.params.length m s c)
    (ran : Machine.exec graph policy fuel (Machine.frame im.proc s) [] m = .ok (.returned ok output,after)) :
    Agreement im.definition.worker m ok output after (C.Views.runWorker im.definition.text fuel c m.regions) := by
  rw [C.Views.runWorker,im.definition.parsed]
  exact entry im.fits h ran

end ViveProofs.Renderer.Views
