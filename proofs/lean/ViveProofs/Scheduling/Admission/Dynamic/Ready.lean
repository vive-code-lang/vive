-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Schedules

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}

def Available (d : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (s : World × σ) :=
  ∀ ticks b, ∃ u v, Hosted.run d p cfg policy t s ticks (timed b) = .ok (u,v)

theorem Available.now (ready : Available d p cfg policy t s) (i : Nat) (b : Bits) :
    ∃ u v, take d p cfg policy i s t b = .ok (u,v) := by
  obtain ⟨_,_,run⟩ := ready [i] (fun _ => b 0)
  obtain ⟨⟨_,_⟩,one,_⟩ := Result.bind_ok run
  exact ⟨_,_,one⟩

private theorem fresh (t : Task) (i : Nat) (ticks : List Nat) : ∃ j ∉ ticks, Route i j t := by
  have bound : ∃ m, ∀ n ∈ ticks, n < m := by
    induction ticks with
    | nil => exact ⟨0,by simp⟩
    | cons k xs ih =>
      obtain ⟨m,h⟩ := ih
      exact ⟨k+m+1,fun n mem => by
        rcases List.mem_cons.mp mem with rfl | m
        · omega
        · have := h n m; omega⟩
  obtain ⟨m,h⟩ := bound
  obtain ⟨j,le,route⟩ := Route.fresh t i m
  exact ⟨j,fun yes => Nat.not_lt_of_ge le (h _ yes),route⟩

theorem Available.next (ready : Available d p cfg policy t s) (step : take d p cfg policy i s t b = .ok (u,v)) :
    Available d p cfg policy u v := by
  intro ticks vote
  obtain ⟨j,unused,route⟩ := fresh t i ticks
  let f := fun k => if j = k then b 0 else vote k
  have run : Hosted.step d p cfg policy j s t (timed f j) = .ok (u,v) := by
    have at_ : timed f j = fun _ => b 0 := by funext a; simp [timed,f]
    rw [at_]
    exact (route.visit (f := Hosted.select d p cfg policy (fun _ => b 0)) (fun _ _ => rfl)).symm.trans step
  obtain ⟨x,z,done⟩ := ready (j::ticks) f
  rw [Hosted.run,run] at done
  refine ⟨x,z,(same (f := vote) (g := f) ?_).trans done⟩
  intro k mem
  have ne : j ≠ k := fun h => unused (h ▸ mem)
  simp [f,ne]

theorem Available.all (ready : Available d p cfg policy t s) (ticks : List Nat) (vote : Nat → Activation → Bool) :
    ∃ u v, Hosted.run d p cfg policy t s ticks vote = .ok (u,v) := by
  induction ticks generalizing t s with
  | nil => exact ⟨_,_,rfl⟩
  | cons i ts ih =>
    obtain ⟨u,v,one⟩ := ready.now i (record i t (vote i) (fun _ => true))
    obtain ⟨x,y,more⟩ := ih (ready.next one)
    rw [recorded] at one
    exact ⟨x,y,by rw [Hosted.run,one]; exact more⟩

/-- Per-turn progress under every ordinary host policy implies
    progress under a stream of grants even if the schedule
    revisits both the timestamp and the identical activation. -/
theorem Available.script (ready : Available d p cfg policy t s) (ticks : List Nat) (b : Bits) :
    ∃ u v rest, Script d p cfg policy t s b ticks u v rest := by
  induction ticks generalizing t s b with
  | nil => exact ⟨_,_,_,.nil⟩
  | cons i _ ih =>
    obtain ⟨_,_,step⟩ := ready.now i b
    obtain ⟨_,_,_,more⟩ := ih (ready.next step) (b.next (asked i t))
    exact ⟨_,_,_,.cons step more⟩

end ViveProofs.Scheduling.Admission.Dynamic
