-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Action
import ViveProofs.Scheduling.Admission.Dynamic.Ready
import ViveProofs.Scheduling.Admission.Host
import Vive.Compiler.Correspondence.Tasks.History.Visit

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open ViveProofs.Concurrency
open Interference (Move Clean leaves supports)
open Confluence (job thread)
open Vive.Compiler.Correspondence.Scheduling (phase turn forms Branch)
variable {s z : World × σ} {bits : Bits}
open Vive.Compiler.Correspondence.Tasks.History (child)

theorem adjusted (pol : RunPolicy) (a : Activation) (bits : Bits) :
    adjust pol a (bits 0) = mode pol a.frame bits := by
  unfold adjust mode
  change (if request a.frame && !bits 0 then _ else _) = _
  cases request a.frame <;> cases bits 0 <;> simp

theorem active {a : Activation} (closed : Closed p)
    (step : take d p cfg policy i s (.active a) bits = .ok (u,z)) :
    Scheduler.active p cfg (mode policy a.frame bits) a s.1 = .ok (u,z.1) ∧ z.2 = s.2 := by
  obtain ⟨w,h⟩ := s
  change Hosted.select d p cfg policy (fun _ => bits 0) a (w,h) = _ at step
  rw [select closed,adjusted] at step
  cases act : Scheduler.active p cfg (mode policy a.frame bits) a w <;> rw [act] at step
  · contradiction
  cases step
  exact ⟨rfl,rfl⟩

theorem restore_active {a : Activation} (closed : Closed p) {w v : World}
    (go : Scheduler.active p cfg (mode policy a.frame bits) a w = .ok (u,v)) :
    take d p cfg policy i (w,h) (.active a) bits = .ok (u,v,h) := by
  change Hosted.select d p cfg policy (fun _ => bits 0) a (w,h) = _
  rw [select closed,adjusted,go]; rfl

abbrev move (p : Checked) (cfg : RunOptions) (pol : RunPolicy) (i : Nat)
    (t : Task) (m : Memory) (b : Bits) (u : Task) (n : Memory) :=
  Move (action p cfg pol) i (job t) (m,b) (job u) (n,b.next (asked i t))

private theorem direct (unpicked : ∀ side, turn i l r ≠ .child side) (safe : Clean (job l) ∧ Clean (job r))
    (ran : take d p cfg policy i s (.joining a site cut l r) bits = .ok (u,z)) :
    move p cfg policy i (.joining a site cut l r) s.1.memory bits u z.1.memory ∧ z.2 = s.2 := by
  induction l using forms <;> induction r using forms
  all_goals first
    | exact (unpicked _ rfl).elim
    | exact False.elim safe.1
    | exact False.elim safe.2
    | obtain ⟨_,_,done⟩ := Result.bind_ok ran; cases done; exact ⟨.collect,rfl⟩

/-- Project one actual turn, retaining the selected subtree,
    memory effect and residual launch decisions. -/
theorem project (closed : Closed p) (live : phase t = .live) (clean : Clean (job t))
    (allow : ∀ a ∈ leaves (job t), supports a) (ran : take d p cfg policy i s t bits = .ok (u,z)) :
    move p cfg policy i t s.1.memory bits u z.1.memory ∧ z.2 = s.2 := by
  induction t generalizing i u with
  | active a =>
    obtain ⟨one,kept⟩ := active closed ran
    exact ⟨extend (a := thread a) (x := (s.1.memory,bits)) (.act (Interference.active (allow _ List.mem_cons_self) one)),kept⟩
  | returned result_ _ _ => cases result_ <;> contradiction
  | joining a site cut l r il ir =>
    cases sel : turn i l r with
    | child side =>
      cases side <;> simp only [move,asked,pick,sel]
      · obtain ⟨u,step,rfl⟩ := child (b := ⟨a,site,cut,.left,r⟩) sel ran
        obtain ⟨left,kept⟩ := il (Confluence.childLeft sel) clean.1 (fun f h => allow f (List.mem_append_left _ h)) step
        exact ⟨.left ((Interference.turn_job ..).trans sel) left,kept⟩
      · obtain ⟨u,step,rfl⟩ := child (b := ⟨a,site,cut,.right,l⟩) sel ran
        obtain ⟨right,kept⟩ := ir (Confluence.childRight sel) clean.2 (fun f h => allow f (List.mem_append_right _ h)) step
        exact ⟨.right ((Interference.turn_job ..).trans sel) right,kept⟩
    | collect | propagate => exact direct (fun _ => by rw [sel]; simp) clean ran

abbrev Data := Serial.StateWith State

def data (t : Task) (s : World × σ) (bits : Bits) : Data := (job t,s.1.memory,bits)

def next (p : Checked) (cfg : RunOptions) (pol : RunPolicy) (tick : Nat) (x y : Data) :=
  Move (action p cfg pol) tick x.1 x.2 y.1 y.2

theorem next.unique (left : next p cfg policy i x y) (right : next p cfg policy i x v) : y = v :=
  Prod.ext (Move.unique left right).1 (Move.unique left right).2

end ViveProofs.Scheduling.Admission.Dynamic
