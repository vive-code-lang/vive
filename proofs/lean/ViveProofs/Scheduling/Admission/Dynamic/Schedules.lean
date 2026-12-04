-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Script

namespace ViveProofs.Scheduling.Admission.Dynamic
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}

abbrev timed (f : Bits) := fun i (_ : Activation) => f i

theorem same {f g : Bits} (eq : ∀ i ∈ ticks, f i = g i) :
    Hosted.run d p cfg policy t s ticks (timed f) = Hosted.run d p cfg policy t s ticks (timed g) := by
  induction ticks generalizing t s with
  | nil => rfl
  | cons i xs ih =>
    have at_ : timed f i = timed g i := funext fun _ => eq _ List.mem_cons_self
    simp only [Hosted.run,at_]
    congr 1; funext pair; obtain ⟨_,_⟩ := pair
    exact ih (fun j h => eq j (List.mem_cons_of_mem _ h))

/-- On a schedule with unique timestamps, the actual host can
    realize any stream by using only the timestamp for its vote. -/
theorem Script.restore (run : Script d p cfg policy t s bits ticks u v rest) (fresh : ticks.Nodup) :
    ∃ f : Bits, Hosted.run d p cfg policy t s ticks (timed f) = .ok (u,v) := by
  induction run with
  | nil => exact ⟨fun _ => true,rfl⟩
  | @cons i start t bits mid x tail last z end_ step _ ih =>
    obtain ⟨unused,distinct⟩ := List.nodup_cons.mp fresh
    obtain ⟨after,done⟩ := ih distinct
    let f := fun j => if i = j then bits 0 else after j
    have one : timed f i = fun _ => bits 0 := by funext a; simp [timed,f]
    refine ⟨f,?_⟩
    unfold take at step
    rw [Hosted.run,one,step]
    apply (same (f := f) (g := after) ?_).trans done
    intro j mem
    have ne : i ≠ j := fun eq => unused (eq ▸ mem)
    simp [f,ne]

theorem same_ticks (fresh : ticks.Nodup) :
    (∃ vote, Hosted.run d p cfg policy t s ticks vote = .ok (u,v)) ↔
      ∃ bits rest, Script d p cfg policy t s bits ticks u v rest := by
  constructor
  · rintro ⟨vote,done⟩
    obtain ⟨b,r⟩ := scripted done (fun _ => true)
    exact ⟨b,_,r⟩
  · rintro ⟨_,_,run⟩
    obtain ⟨vote,actual⟩ := run.restore fresh
    exact ⟨_,actual⟩

/-- Reassign distinct increasing timestamps, retaining identical
    selected visits, decisions, final world and host state. -/
theorem Script.retime (run : Script d p cfg policy t s bits ticks u v rest) (start : Nat) :
    ∃ xs : List Nat, xs.Pairwise (· < ·) ∧ (∀ i ∈ xs, start ≤ i) ∧ xs.length = ticks.length ∧
      Script d p cfg policy t s bits xs u v rest := by
  induction run generalizing start with
  | nil => exact ⟨[],by simp,by simp,rfl,.nil⟩
  | @cons i start_ t bits mid x tail last z end_ step _ ih =>
    obtain ⟨j,bound,route⟩ := Route.fresh t i start
    obtain ⟨xs,sorted,ge,size,more⟩ := ih (j+1)
    have one : take d p cfg policy j start_ t bits = .ok (mid,x) :=
      (route.visit (f := Hosted.select d p cfg policy (fun _ => bits 0)) (fun _ _ => rfl)).symm.trans step
    have ask : asked i t = asked j t := by simp only [asked,route.pick_eq]
    rw [ask] at more
    refine ⟨j::xs,.cons ge sorted,?_,by simp [size],.cons one more⟩
    intro k h
    rcases List.mem_cons.mp h with rfl | hit
    · exact bound
    · exact Nat.le_trans (Nat.le_succ_of_le bound) (ge _ hit)

theorem Script.reproducible (run : Script d p cfg policy t s bits ticks u v rest) :
    ∃ ys : List Nat, ∃ f : Bits, ys.length = ticks.length ∧ Hosted.run d p cfg policy t s ys (timed f) = .ok (u,v) := by
  obtain ⟨xs,sorted,_,size,more⟩ := run.retime 0
  obtain ⟨vote,actual⟩ := more.restore (sorted.imp (fun h => Nat.ne_of_lt h))
  exact ⟨xs,vote,size,actual⟩

/-- Exact equivalence of possible states at every step count.
    This includes provider waits, partial trees and cancelled
    branches, with no typing or progress assumptions. -/
theorem prefix_iff :
    (∃ ticks : List Nat, ticks.length = n ∧ ∃ vote, Hosted.run d p cfg policy t s ticks vote = .ok (u,v)) ↔
      ∃ ticks : List Nat, ticks.length = n ∧ ∃ bits rest, Script d p cfg policy t s bits ticks u v rest := by
  constructor
  · rintro ⟨ticks,len,vote,done⟩
    obtain ⟨b,r⟩ := scripted done (fun _ => true)
    exact ⟨ticks,len,b,_,r⟩
  · rintro ⟨ticks,len,b,_,run⟩
    obtain ⟨xs,f,size,actual⟩ := run.reproducible
    exact ⟨xs,size.trans len,_,actual⟩

end ViveProofs.Scheduling.Admission.Dynamic
