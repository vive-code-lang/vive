-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Program
import Vive.C.Scalar.Shared.Program
import ViveProofs.Renderer.Shared.Allocation
import ViveProofs.Renderer.Shared.Release

/-!
# The suspended caller invariant

The physical stack holds each caller's address map. The isolated
stack remembers its store at entry to the call. Their relationship
records which addresses were lent, and that all earlier objects
outside the live frame still contain their original values. This
property composes through arbitrary nested calls.
-/
namespace ViveProofs.Renderer.Shared
open Vive.C.Scalar
open Vive.C.Scalar.Shared (Frame)
variable {B : Type}

inductive Stack (home : Frame) : Frame → Store → List (Shared.Saved B) → List (Program.Saved B) → Prop where
  | root (valid : Valid home heap) : Stack home home heap [] []
  | push (prior : Stack home parent before outer saved)
      (ptr : Loan parent site w.address) (valid : Valid (parent.nest site w.address n) heap)
      (kept : Retains parent.limit (parent.nest site w.address n) before heap) :
      Stack home (parent.nest site w.address n) heap (⟨w,parent,site⟩ :: outer)
        (⟨w,parent.view before,site⟩ :: saved)

inductive Related (home : Frame) : Shared.State B → Program.State B → Prop where
  | running (link : Stack home f current.store outer saved) :
      Related home (.running w f current outer) (.running w (f.project current) saved)
  | returned : Related home (.returned ok heap) (.returned ok (home.view heap))
  | undefined : Related home .undefined .undefined

theorem Related.status (r : Related (B := B) home x y) : x.view home = y.view := by cases r <;> rfl

variable {w : Worker B} {f : Frame} {heap : Store} {outer : List (Shared.Saved B)} {saved : List (Program.Saved B)}

theorem Stack.valid (link : Stack home f heap outer saved) : Valid f heap := by
  cases link with
  | root ok => exact ok
  | push _ _ valid _ => exact valid

theorem Stack.changed (link : Stack home f heap outer saved) (ok : Valid f after_ ∧ Protects f heap after_) :
    Stack home f after_ outer saved := by
  cases link with
  | root => exact .root ok.1
  | push prior ptr _ kept => exact .push prior ptr ok.1 (kept.update ok.2)

theorem initial (bound : Bounded w.vars.length heap) :
    Related (Frame.root w.vars.length) (Shared.initial w heap) (.running w ⟨w.entry,heap⟩ []) :=
  .running (.root ⟨fun eq => eq,bound⟩)

theorem enter (link : Stack home f heap outer saved) :
    Related home (Shared.enterWith callee site w f heap outer)
      (Program.enterWith callee site w (f.view heap) saved) := by
  cases callee with
  | none => exact .undefined
  | some worker =>
    simp only [Shared.enterWith,Program.enterWith]
    rw [←prepared (n := worker.vars.length) link.valid]
    cases ok : f.acquire site w.address worker.params (worker.storage []) heap with
    | none => exact .undefined
    | some child =>
      have fits : worker.params.length ≤ worker.vars.length := by simp [Worker.vars]
      obtain ⟨ptr,valid,kept⟩ := acquired link.valid fits (storage worker []) ok
      exact .running (.push link ptr valid (fun i h _ => kept i h))

theorem finish (link : Stack home f heap outer saved) :
    Related home (Shared.finish ok heap outer) (Program.finish ok (f.view heap) saved) := by
  cases link with
  | root => exact .returned
  | push prior ptr valid kept =>
    simp only [Shared.finish,Program.finish,←restored prior.valid ptr kept]
    exact .running (prior.changed (released prior.valid kept))

end ViveProofs.Renderer.Shared
