-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Ballots.Flexible

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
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
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
open Interference (Action Crosses Commute Flexible Independent Chain Normal)
open Confluence (Thread Job)
variable {poll : Poller σ} {e : Session σ}

open Interference.Choices (Free PairState possible step Route)
abbrev Point (σ : Type) := PairState (Memory × σ)

def view (t : Task) (s : World × σ) : Point σ := (job t,s.1.memory,s.2)

def Located (e : Session σ) (x : Point σ) := ∃ t s, e.Seen t s ∧ view t s = x

theorem forward (model : Model e poll) (seen_ : e.Seen t s) (live : phase t = .live)
    (go : e.step i s t bits = .ok (u,z)) : step (family e poll) i (bits 0) (view t s) (view u z) := by
  have turn_ := (model.advance (bits := fixed (bits 0)) seen_ live go).1
  simp only [fixed_next] at turn_
  exact move_iff.mp turn_

theorem actual (model : Model e poll) (seen_ : e.Seen t s) (move : step (family e poll) i b (view t s) x) :
    ∃ u z, e.step i s t (fixed b) = .ok (u,z) ∧ view u z = x := by
  have follow_ : Projection.follows (act e poll) i (snapshot t s (fixed b)) (mark b x) := move_iff.mpr move
  obtain ⟨u,z,go,eq,_⟩ := model.actual seen_ follow_
  exact ⟨u,z,go,congrArg (fun p => (p.1,detach p.2)) eq⟩

theorem mobility (c : Workers src p name target nominal) (fit : aligned c.proc xs) (service : Supplies p c.names d poll)
    (protected_ : c.Protected xs) (layout : Arranged p poll) :
    let e := c.session d cfg policy xs m h
    Free (family e poll) (Located e) := by
  let model := c.coupled (cfg := cfg) (policy := policy) (m := m) (h := h) fit service
  refine ⟨?_,?_,?_,?_⟩
  · rintro _ _ ⟨t,s,seen_,rfl⟩ ⟨i,b,go⟩
    obtain ⟨_,_,one,rfl⟩ := actual model seen_ go
    exact ⟨_,_,seen_.after one,rfl⟩
  · rintro _ ⟨_,_,seen_,rfl⟩
    exact (c.safe fit service.replies seen_).1
  · rintro _ ⟨_,_,seen_,rfl⟩
    exact choices layout (c.visits fit service.replies seen_) (c.protected_memory fit service layout protected_ seen_)
  · rintro _ _ ⟨t,s,seen_,rfl⟩ ⟨_,_,go⟩ i b
    have live := (Interference.phase_job t).symm.trans (Move.live go)
    have allowed : ∃ u z, take d p cfg policy i s t (fixed b) = .ok (u,z) := by
      rcases layout.errors with only_ | answers
      · obtain ⟨_,_,step_,_⟩ := actual model seen_ go
        obtain ⟨_,_,this_⟩ := c.all fit service only_ seen_ step_ i
        rw [take_other (other := fixed b) (cfg := cfg) (policy := policy) service.linked (model.advance seen_ live this_).1]
        exact c.deferred_now fit service.replies seen_ i (fixed b)
      · exact (seen_.ready (c.available fit service.replies (answers.accepts service.linked))).now i (fixed b)
    obtain ⟨u,z,act_⟩ := allowed
    exact ⟨view u z,forward model (bits := fixed b) seen_ live act_⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
