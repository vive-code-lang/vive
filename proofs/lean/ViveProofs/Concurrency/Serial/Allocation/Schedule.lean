-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Serial.Allocation.Instruction
import ViveProofs.Concurrency.Serial.Left
import ViveProofs.Concurrency.Interference.Full
import Vive.Core.Reference.Interleaving.Bridge.Allocation

/-! The entry and continuation checks preserve issuer freshness at
    every reached worker. Thus projection transports full-state
    confluence to the serial host route, including caller faults. -/
namespace ViveProofs.Concurrency.Serial.Allocation
open Vive.Core Reference
open Scheduler (Activation Task World)

open Vive.Compiler.Correspondence
open Confluence (job)

private theorem finish {l r : Task} (wait : ∀ side, Scheduling.turn tick l r ≠ .child side)
    (here : Parked p a site) (ran : Scheduler.step p {} policy tick w (.joining a site cut l r) = .ok (u,z)) :
    State p u := by
  induction l using Scheduling.forms <;> induction r using Scheduling.forms
  all_goals first
    | exact (wait _ rfl).elim
    | (cases ran; trivial)
    | (obtain ⟨_,_,done⟩ := Result.bind_ok ran
       cases done
       exact ⟨here.member,(here.ready _ _).cursor,here.stack⟩)

theorem State.step (h : State p t) (fit : shape p) (ran : Scheduler.step p {} policy i w t = .ok (u,z)) : State p u := by
  induction t generalizing i u with
  | active a => exact Current.moves fit h ran
  | returned => cases ran; trivial
  | joining a site c l r il ir =>
    cases pick : Scheduling.turn i l r with
    | child side =>
      cases side
      · obtain ⟨_,rfl,move⟩ := Routing.moved ⟨a,site,c,.left,r⟩ pick ran
        exact ⟨h.1,il h.2.1 move,h.2.2⟩
      · obtain ⟨_,rfl,move⟩ := Routing.moved ⟨a,site,c,.right,l⟩ pick ran
        exact ⟨h.1,h.2.1,ir h.2.2 move⟩
    | collect | propagate => exact finish (fun _ => by rw [pick]; simp) h.1 ran

theorem State.schedule (h : State p t) (fit : shape p) (ran : Interleaving.Schedule.run p {} policy t w ticks = .ok (u,z)) : State p u := by
  induction ticks generalizing t w with
  | nil => cases ran; exact h
  | cons _ _ ih =>
    obtain ⟨⟨_,_⟩,move,tail⟩ := Result.bind_ok ran
    exact ih (h.step fit move) tail

theorem State.projects (h : State p t) (fit : shape p) : Interference.Projects p {} policy w t := by
  induction t with
  | active => exact fun ran => Current.action fit h ran
  | returned => trivial
  | joining _ _ _ _ _ il ir => exact ⟨il h.2.1,ir h.2.2⟩

private theorem clean (ok : Routing.clean t) : Interference.Clean (job t) := by
  induction t with
  | active => trivial
  | returned s _ _ => cases s <;> exact ok
  | joining _ _ _ _ _ il ir => exact ⟨il ok.1,ir ok.2⟩

private theorem liveClean (live : Scheduling.phase t = .live) (ok : Interference.Full.Safe t) : Interference.Clean (job t) := by
  cases t with
  | active => trivial
  | returned s _ _ => cases s <;> contradiction
  | joining => exact ⟨clean ok.1,clean ok.2⟩

abbrev Profile := Vive.Core.Reference.Interleaving.Bridge.Allocation.Profile

theorem Profile.linear (schema : Profile p q) (found : p.findProc? name = some q) (arity : args.size = q.decl.args.length)
    (conn : Interference.Full.Connection (Interference.Source.entry p {} policy q args m)) :
    Serial.Linear (Interference.Source.entry p {} policy q args m) := by
  have start : State p (Interleaving.Runnable.boot q args m).1 := by
    let g := Interleaving.Runnable.grants q
    have alloc := beginning (base := {protocols := g.shared, memory := m}) (grants := g.initial 17) schema.2 arity
    exact ⟨List.mem_of_find?_eq_some (Checked.findProc?_eq p name ▸ found),alloc,by simp [Stack]⟩
  refine ⟨⟨conn.ready,?_⟩,fun h => (conn.result h h).1 rfl,fun h len => ⟨_,_,_,conn.run h len,rfl⟩⟩
  intro ticks t w u z prior live move
  have all := State.schedule start schema.1 prior
  have safe := (conn.legal ⟨ticks,prior⟩).1
  exact Interference.projectWith live (liveClean live safe) (all.projects schema.1) move

end ViveProofs.Concurrency.Serial.Allocation
