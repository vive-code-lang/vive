-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Opening.Activation

/-! # The first-interaction projection of a task tree

    A selected child advances its own cursor. A completed fork
    restores the parent cursor without changing the queue. -/
namespace ViveProofs.Concurrency.Communication
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)

namespace Opening
open Agreement.Opening
open Waiting.Network (signals cursor state)
open Authority (Ready)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Runtime.Service (RunOptions)

open Waiting.Network (settle joinReader)
open Agreement.Opening (advance)
open Vive.Compiler.Correspondence.Scheduling (turn)

private theorem Arrives.left (h : Arrives p w l v child) :
    Arrives p w (.joining a site cut l r) v (.joining a site cut child r) := by
  obtain ⟨b,has,clear_⟩ := h
  refine ⟨b,?_,clear_⟩
  rw [cursor,Agreement.Opening.advance]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_,has,rfl⟩))

private theorem Arrives.right (h : Arrives p w r v child) :
    Arrives p w (.joining a site cut l r) v (.joining a site cut l child) := by
  obtain ⟨b,has,clear_⟩ := h
  refine ⟨b,?_,clear_⟩
  rw [cursor,Agreement.Opening.advance]
  exact List.mem_append_right _ (List.mem_map.mpr ⟨_,has,rfl⟩)

private theorem settled (h : settle name pc ks cut l r = some x) :
    (true,x,s) ∈ Agreement.Opening.advance p s (.join name pc ks cut l r) := by
  rw [Agreement.Opening.advance,h]
  exact List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)

variable {p : Checked} {cfg : RunOptions} {w : World} {plan : Authority.Plan p} {id : Nat}

private theorem collect (fresh : clear w.protocols) (done_ : ∀ side, turn i l r ≠ .child side)
    (step : Scheduler.visit f i w (.joining a site cut l r) = .ok (u,v)) :
    Arrives p w (.joining a site cut l r) v u := by
  induction l using Vive.Compiler.Correspondence.Scheduling.forms <;> induction r using Vive.Compiler.Correspondence.Scheduling.forms
  all_goals first
    | exact (done_ _ rfl).elim
    | cases step; exact ⟨true,settled rfl,fun _ => fresh⟩
    | obtain ⟨_,rejoin,finish⟩ := Result.bind_ok step
      cases finish
      refine ⟨true,settled ?_,fun _ => fresh⟩
      simp only [cursor,settle,joinReader rejoin,Option.map]
      rfl

theorem visit (io : cfg.channelIO = true) (fresh : clear w.protocols)
    (h : Ready plan id w.protocols d q t) (valid : (Authority.model id).world w.protocols)
    (live : phase t = .live) (run : Scheduler.visit (productive p cfg policy) i w t = .ok (u,v)) :
    Arrives p w t v u := by
  induction t generalizing i u d q with
  | active => exact advances io fresh h valid run
  | returned stop => cases stop <;> contradiction
  | joining a site cut left right il ir =>
    cases h with
    | joining _ _ _ _ l r =>
      cases sel : turn i left right with
      | child side =>
        cases side
        · obtain ⟨child,rfl,ran⟩ := Routing.moved ⟨a,site,cut,.left,right⟩ sel run
          exact (il l (Confluence.childLeft sel) ran).left
        · obtain ⟨child,rfl,ran⟩ := Routing.moved ⟨a,site,cut,.right,left⟩ sel run
          exact (ir r (Confluence.childRight sel) ran).right
      | propagate | collect => exact collect fresh (by simp [sel]) run

end Opening

end ViveProofs.Concurrency.Communication
