-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Project
import ViveProofs.Concurrency.Interference.Sites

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

structure Session (σ : Type) extends Interference.Source where
  driver : Hosted.Driver σ
  host : σ

namespace Session

def boot (p : Checked) (cfg : RunOptions) (pol : RunPolicy) (q : CheckedProc) (xs : Slots)
    (m : Memory) (driver : Hosted.Driver σ) (host : σ) : Session σ :=
  ⟨Interference.Source.entry p cfg pol q xs m,driver,host⟩

variable (e : Session σ)
abbrev initial := (e.world,e.host)
abbrev follows := Script e.driver e.graph e.cfg e.policy
abbrev path := e.follows e.start e.initial
abbrev run (ticks : List Nat) (vote : Nat → Activation → Bool) := Hosted.run e.driver e.graph e.cfg e.policy e.start e.initial ticks vote
abbrev ready := Available e.driver e.graph e.cfg e.policy
abbrev step := take e.driver e.graph e.cfg e.policy
abbrev advance := next e.graph e.cfg e.policy
abbrev origin (bits : Bits) := data e.start e.initial bits

def Seen (t : Task) (s : World × σ) := ∃ ticks vote, e.run ticks vote = .ok (t,s)

theorem initial_seen : e.Seen e.start e.initial := ⟨[],fun _ _ => true,rfl⟩

variable {e : Session σ}

theorem seen (r : e.path bits ticks t s rest) : e.Seen t s := by
  obtain ⟨_,_,_,steps⟩ := r.reproducible
  exact ⟨_,_,steps⟩

theorem Seen.after (h : e.Seen t s) (act : e.step i s t bits = .ok (u,z)) : e.Seen u z := by
  obtain ⟨_,_,actual⟩ := h
  obtain ⟨_,before⟩ := scripted actual bits
  exact seen (e := e) (before.append (.cons act .nil))

private theorem later (r : e.follows t s b ticks u z rest) (ok : e.ready t s) : e.ready u z := by
  induction r with
  | nil => exact ok
  | cons one _ ih => exact ih (ok.next one)

structure Model (e : Session σ) : Prop where
  closed : Closed e.graph
  available : e.ready e.start e.initial
  safe : ∀ {t s}, e.Seen t s → Clean (job t) ∧ ∀ a ∈ leaves (job t), supports a

theorem Seen.ready (saw : e.Seen t s) (ready_ : e.ready e.start e.initial) : e.ready t s := by
  obtain ⟨_,_,run⟩ := saw
  obtain ⟨_,past⟩ := scripted run (fun _ => true)
  exact later (e := e) past ready_

theorem Model.ready (m : e.Model) (saw : e.Seen t s) : e.ready t s := saw.ready m.available

theorem Model.advance (m : e.Model) (seen_ : e.Seen t s) (live : phase t = .live)
    (go : e.step i s t bits = .ok (u,z)) :
    e.advance i (data t s bits) (data u z (bits.next (asked i t))) ∧ z.2 = s.2 :=
  project m.closed live (m.safe seen_).1 (m.safe seen_).2 go

/-- From any reachable state, the projected move is realized
    by the actual host on the very same timestamp. -/
theorem Model.actual (m : e.Model) (seen_ : e.Seen t s) (go : e.advance i (data t s bits) v) :
    ∃ u z, e.step i s t bits = .ok (u,z) ∧ data u z (bits.next (asked i t)) = v ∧ z.2 = s.2 := by
  obtain ⟨_,_,act⟩ := (m.ready seen_).now i bits
  have live : phase t = .live := (Interference.phase_job t).symm.trans (Move.live go)
  obtain ⟨run,kept⟩ := m.advance seen_ live act
  exact ⟨_,_,act,next.unique run go,kept⟩

end Session

end ViveProofs.Scheduling.Admission.Dynamic
