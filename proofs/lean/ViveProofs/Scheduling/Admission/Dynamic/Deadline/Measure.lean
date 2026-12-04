-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Turn

namespace ViveProofs.Scheduling.Admission.Dynamic.Deadline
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
open Dynamic.History (pack marker)
variable {e : Session σ}


/-- Count the actual scheduler visits until the first return.
    A probe that ends while a worker is live has no reading. -/
def count (e : Session σ) (t : Task) (s : World × σ) (bits : Bits) (ticks : List Nat) : Option Nat :=
  if phase t = .live then
    match ticks with
    | [] => none
    | i :: ts =>
      match e.step i s t bits with
      | .error _ => none
      | .ok (u,z) => (count e u z (bits.next (asked i t)) ts).map Nat.succ
  else some 0

abbrev clock (e : Session σ) := count e e.start e.initial

theorem trace (r : count e t s bits ticks = some k) :
    k ≤ ticks.length ∧ ∃ u z b, e.follows t s bits (ticks.take k) u z b ∧ phase u ≠ .live := by
  induction ticks generalizing t s bits k with
  | nil =>
    simp only [count] at r
    split at r <;> try contradiction
    cases r
    exact ⟨by simp,_,_,_,.nil,by assumption⟩
  | cons i ts ih =>
    rw [count.eq_def] at r
    split at r
    · cases go : e.step i s t bits with
      | error msg => simp [go] at r
      | ok pair =>
        obtain ⟨u,z⟩ := pair
        simp only [go] at r
        obtain ⟨n,rest,rfl⟩ := Option.map_eq_some.mp r
        obtain ⟨le,_,_,_,path_,last⟩ := ih rest
        exact ⟨Nat.succ_le_succ le,_,_,_,.cons go path_,last⟩
    · cases r
      exact ⟨by simp,_,_,_,.nil,by assumption⟩

private theorem early (run : e.follows t s bits xs u z r) (stop_ : phase u ≠ .live) (tail : List Nat) :
    ∃ j ≤ xs.length, count e t s bits (xs ++ tail) = some j := by
  induction run with
  | nil => exact ⟨0,by simp,by rw [count.eq_def,if_neg stop_]⟩
  | @cons i s t b mid x ts _ _ _ step _ ih =>
    by_cases live : phase t = .live
    · obtain ⟨j,le,read⟩ := ih stop_
      refine ⟨j+1,Nat.succ_le_succ le,?_⟩
      change e.step i s t b = _ at step
      simp [count,live,step,read]
    · exact ⟨0,by simp,by rw [count.eq_def,if_neg live]⟩

theorem reads : (clock e bits ticks).isSome ↔ Returns e bits ticks := by
  constructor
  · intro hit
    obtain ⟨n,measure⟩ := Option.isSome_iff_exists.mp hit
    obtain ⟨_,t,s,b,run,done⟩ := trace measure
    refine ⟨t,s,b,?_,done⟩
    cases t <;> try contradiction
    rw [←List.take_append_drop n ticks]
    exact run.append idle
  · rintro ⟨_,_,_,run,done⟩
    obtain ⟨j,_,go⟩ := early run done []
    rw [List.append_nil] at go
    exact Option.isSome_iff_exists.mpr ⟨j,go⟩

variable (time : Limit e bits n rest)
include time

private theorem minimum (measure : clock e bits ticks = some k) : n ≤ k ∧ k ≤ ticks.length := by
  obtain ⟨le,_,_,_,go,stop_⟩ := trace measure
  have size : (ticks.take k).length = k := by simp [Nat.min_eq_left le]
  exact ⟨size ▸ time.lower ⟨_,_,_,go,stop_⟩,le⟩

private theorem enough (le : n ≤ ticks.length) : clock e bits ticks = some n := by
  have size : (ticks.take n).length = n := by simp [Nat.min_eq_left le]
  obtain ⟨_,_,done,stop_⟩ := time.reached (ticks := ticks.take n) (Nat.le_of_eq size.symm)
  obtain ⟨k,bound,read⟩ := early done stop_ (ticks.drop n)
  rw [List.take_append_drop] at read
  have ge := (minimum time read).1
  rw [Nat.le_antisymm (size ▸ bound) ge] at read
  exact read

theorem measured : clock e bits ticks = some k ↔ k = n ∧ n ≤ ticks.length := by
  constructor
  · intro found
    obtain ⟨a,b⟩ := minimum time found
    have le := Nat.le_trans a b
    exact ⟨Option.some.inj (found.symm.trans (enough time le)),le⟩
  · rintro ⟨rfl,ge⟩
    exact enough time ge

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
