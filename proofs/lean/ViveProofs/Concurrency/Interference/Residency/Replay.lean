-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Interference.Residency.Active
import Vive.Compiler.Correspondence.Tasks.History.Visit

namespace ViveProofs.Concurrency.Interference.Residency
open Vive.Core Reference

open Scheduler (Task World)
open Interleaving
open Confluence (frames picked accepts)
open Vive.Compiler.Correspondence
open Vive.Compiler.Correspondence.Scheduling (Branch forms)
open Vive.Compiler.Correspondence.Tasks.History (child)

private theorem together (ready : ∀ side, Scheduling.turn tick l r ≠ .child side)
    (ok : Scheduler.visit move tick w (.joining a site c l r) = .ok (t,v)) :
    Scheduler.visit move tick (world w) (.joining a site c l r) = .ok (t,world v) := by
  induction l using forms <;> induction r using forms
  all_goals try exact (ready _ rfl).elim
  all_goals rw [Scheduler.visit.eq_def] at ok ⊢
  all_goals first
    | (cases ok; rfl)
    | (obtain ⟨_,h,ok⟩ := Result.bind_ok ok; cases ok; dsimp only; rw [h]; rfl)

private theorem inner {b : Branch} (dir : b.selected tick t) (yes : Scheduler.visit move (tick/2) (world w) t = .ok (u,world v)) :
    Scheduler.visit move tick (world w) (b.place t) = .ok (b.place u,world v) := by
  rw [b.visit dir,yes]; rfl

theorem step (good : ∀ a ∈ picked i t, accepts a (fun _ => bounded)) (ok : Scheduler.step p cfg policy i w t = .ok (u,z)) :
    Scheduler.step p cfg policy i (world w) t = .ok (u,world z) := by
  induction t generalizing i u with
  | active => exact active (good _ List.mem_cons_self) ok
  | returned => cases ok; rfl
  | joining a site c l r lhs rhs =>
    cases take : Scheduling.turn i l r with
    | child side =>
      cases side with
      | left =>
        obtain ⟨x,go,rfl⟩ := child (b := ⟨a,site,c,.left,r⟩) take ok
        simp only [picked,take] at good
        exact inner (b := ⟨a,site,c,.left,r⟩) take (lhs good go)
      | right =>
        obtain ⟨x,go,rfl⟩ := child (b := ⟨a,site,c,.right,l⟩) take ok
        simp only [picked,take] at good
        exact inner (b := ⟨a,site,c,.right,l⟩) take (rhs good go)
    | collect | propagate => exact together (by simp [take]) ok

/-- Replay a prefix with exactly the same tasks and bytes.
    Operations in this profile do not inspect or change the
    vacancy flags of byte allocations. -/
theorem run (good : ∀ a ∈ frames p cfg policy t w ticks, accepts a (fun _ => bounded))
    (ok : Schedule.run p cfg policy t w ticks = .ok (u,z)) :
    Schedule.run p cfg policy t (world w) ticks = .ok (u,world z) := by
  induction ticks generalizing t w with
  | nil => cases ok; rfl
  | cons i rest ih =>
    by_cases live : Scheduling.phase t = .live
    · obtain ⟨⟨x,n⟩,first,done⟩ := Result.bind_ok ok
      simp only [frames,Confluence.observe,live,↓reduceIte,first] at good
      have one := step (fun a mem => good a (List.mem_append_left _ mem)) first
      rw [Schedule.run,one]
      exact ih (fun a mem => good a (List.mem_append_right _ mem)) done
    · cases t <;> try contradiction
      rw [Schedule.idle] at ok ⊢
      cases ok
      rfl

end ViveProofs.Concurrency.Interference.Residency
