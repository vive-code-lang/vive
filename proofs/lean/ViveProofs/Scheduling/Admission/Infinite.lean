-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Time
import Vive.Compiler.Correspondence.Scheduling.Infinite

namespace ViveProofs.Scheduling.Admission
open Vive.Core Reference

open Interleaving
open Vive.Compiler.Correspondence.Scheduling (driven phase Diverges)
open Scheduler (Task World)
open Vive.Runtime.Service (RunOptions)
variable {driver : Hosted.Driver σ}

/-- Every finite prefix of every selector stream still has a
    live worker. This includes an actual successor at each tick. -/
def Endless (driver : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (vote : Votes)
    (initial : Task × World × σ) :=
  ∀ ticks, ∃ u, Hosted.run driver p cfg policy initial.1 initial.2 ticks vote = .ok u ∧ phase u.1 = .live

theorem Endless.live (h : Endless driver p cfg policy vote s) : phase s.1 = .live := by
  obtain ⟨_,old,live⟩ := h []
  cases old
  exact live

theorem Endless.next (all : Endless driver p cfg policy vote state) (tick : Nat) :
    ∃ s, Hosted.step driver p cfg policy tick state.2 state.1 (vote tick) = .ok s ∧ Endless driver p cfg policy vote s := by
  obtain ⟨_,one,_⟩ := all [tick]
  obtain ⟨u,move,_⟩ := Result.bind_ok one
  refine ⟨u,move,?_⟩
  intro ticks
  obtain ⟨v,run,cont⟩ := all (tick::ticks)
  rw [Hosted.run,move] at run
  exact ⟨v,run,cont⟩

theorem Endless.infinite (h : Endless driver p cfg policy vote state) : Diverges (driven driver p cfg policy vote) state := by
  apply Vive.Analysis.Infinite.coinduct h
  intro s all
  obtain ⟨t,one,rest⟩ := all.next 0
  exact ⟨t,⟨all.live,0,one⟩,rest⟩

theorem live_prefix (h : Diverges (driven driver p cfg policy vote) state) (n : Nat) :
    ∃ ticks, ticks.length = n ∧ ¬Stops (Hosted.run driver p cfg policy state.1 state.2 ticks vote) := by
  induction n generalizing state with
  | zero =>
    refine ⟨[],rfl,?_⟩
    rintro ⟨stop,_,_,_,eq⟩
    obtain ⟨_,⟨live,_⟩,_⟩ := h.tail
    have pos := congrArg Prod.fst (Except.ok.inj eq)
    rw [pos] at live
    cases stop <;> contradiction
  | succ n ih =>
    obtain ⟨u,⟨_,tick,one⟩,inf⟩ := h.tail
    obtain ⟨ticks,count,not_⟩ := ih inf
    refine ⟨tick::ticks,by simp [count],?_⟩
    change Hosted.step driver p cfg policy tick state.2 state.1 (vote tick) = .ok u at one
    rw [Hosted.run,one]
    exact not_

end ViveProofs.Scheduling.Admission
