-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Projection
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

theorem pick_mem {a : Activation} (hit : pick i t = some a) : thread a ∈ leaves (job t) := by
  induction t generalizing i with
  | active a =>
    cases Option.some.inj hit
    exact List.mem_singleton_self _
  | returned => cases hit
  | joining _ _ _ l r il ir =>
    simp only [pick] at hit
    split at hit
    · exact List.mem_append_left _ (il hit)
    · exact List.mem_append_right _ (ir hit)
    · cases hit

theorem adjusted (pol : RunPolicy) (a : Activation) (bits : Bits) :
    adjust pol a (bits 0) = mode pol a.frame bits := by
  unfold adjust mode
  change (if request a.frame && !bits 0 then _ else _) = _
  cases request a.frame <;> cases bits 0 <;> simp

theorem active_empty {a : Activation} (no : Provider.Replay.request? p a.frame = none)
    (step : take d p cfg policy i s (.active a) bits = .ok (u,z)) :
    Scheduler.active p cfg (mode policy a.frame bits) a s.1 = .ok (u,z.1) ∧ z.2 = s.2 := by
  obtain ⟨w,h⟩ := s
  change Hosted.select d p cfg policy (fun _ => bits 0) a (w,h) = _ at step
  rw [select_empty no,adjusted] at step
  cases act : Scheduler.active p cfg (mode policy a.frame bits) a w <;> rw [act] at step
  · contradiction
  cases step
  exact ⟨rfl,rfl⟩

theorem restore_active_empty {a : Activation} (no : Provider.Replay.request? p a.frame = none) {w v : World}
    (go : Scheduler.active p cfg (mode policy a.frame bits) a w = .ok (u,v)) :
    take d p cfg policy i (w,h) (.active a) bits = .ok (u,v,h) := by
  change Hosted.select d p cfg policy (fun _ => bits 0) a (w,h) = _
  rw [select_empty no,adjusted,go]; rfl

theorem active {a : Activation} (closed : Closed p)
    (step : take d p cfg policy i s (.active a) bits = .ok (u,z)) :
    Scheduler.active p cfg (mode policy a.frame bits) a s.1 = .ok (u,z.1) ∧ z.2 = s.2 :=
  active_empty (Closed.absent closed) step

theorem restore_active {a : Activation} (closed : Closed p) {w v : World}
    (go : Scheduler.active p cfg (mode policy a.frame bits) a w = .ok (u,v)) :
    take d p cfg policy i (w,h) (.active a) bits = .ok (u,v,h) := restore_active_empty (Closed.absent closed) go

abbrev move (p : Checked) (cfg : RunOptions) (pol : RunPolicy) (i : Nat)
    (t : Task) (m : Memory) (b : Bits) (u : Task) (n : Memory) :=
  Move (action p cfg pol) i (job t) (m,b) (job u) (n,b.next (asked i t))

/-- Project one actual turn, retaining the selected subtree,
    memory effect and residual launch decisions. -/
theorem project (closed : Closed p) (live : phase t = .live) (clean : Clean (job t))
    (allow : ∀ a ∈ leaves (job t), supports a) (ran : take d p cfg policy i s t bits = .ok (u,z)) :
    move p cfg policy i t s.1.memory bits u z.1.memory ∧ z.2 = s.2 := by
  apply Projection.project (v := Projection.closed) (op := action p cfg policy) ?_ live clean allow ran
  intro i a u permit run
  obtain ⟨one,kept⟩ := active closed run
  exact ⟨extend (a := thread a) (x := (s.1.memory,bits)) (.act (Interference.active permit one)),kept⟩

abbrev Data := Serial.StateWith State

def data (t : Task) (s : World × σ) (bits : Bits) : Data := (job t,s.1.memory,bits)

def next (p : Checked) (cfg : RunOptions) (pol : RunPolicy) (tick : Nat) (x y : Data) :=
  Move (action p cfg pol) tick x.1 x.2 y.1 y.2

theorem next.unique (left : next p cfg policy i x y) (right : next p cfg policy i x v) : y = v :=
  Prod.ext (Move.unique left right).1 (Move.unique left right).2

end ViveProofs.Scheduling.Admission.Dynamic
