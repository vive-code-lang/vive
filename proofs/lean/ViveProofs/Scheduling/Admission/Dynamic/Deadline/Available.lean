-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Turn
import ViveProofs.Scheduling.Admission.Scenario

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

def All (e : Session σ) (ticks : List Nat) := ∀ f, Stops (e.run ticks f)
abbrev Budget (e : Session σ) := Threshold (All e)

private theorem voted (go : ∀ b, ∃ u v r, Script d p cfg policy t s b ticks u v r ∧ phase u ≠ .live)
    (f : Nat → Activation → Bool) : ∃ u v, Hosted.run d p cfg policy t s ticks f = .ok (u,v) ∧ phase u ≠ .live := by
  induction ticks generalizing t s with
  | nil =>
    obtain ⟨_,_,_,done,no⟩ := go marker
    cases done
    exact ⟨_,_,rfl,no⟩
  | cons i ts ih =>
    obtain ⟨_,_,_,head,_⟩ := go (record i t (f i) marker)
    cases head with
    | @cons _ _ _ _ u v _ _ _ _ step _ =>
      rw [recorded] at step
      rw [Hosted.run,step]
      apply ih (s := v) (t := u)
      intro b
      obtain ⟨_,_,_,first_,no⟩ := go (record i t (f i) b)
      cases first_ with
      | cons one tail =>
        rw [recorded] at one
        cases one.symm.trans step
        rw [consumed] at tail
        exact ⟨_,_,_,tail,no⟩

theorem enough (finished : ∀ b, Returns e b ticks) : All e ticks := by
  intro vote
  obtain ⟨t,w,run,end_⟩ := voted finished vote
  cases t <;> try contradiction
  exact ⟨_,_,_,_,run⟩

private theorem earlier (ok : Hosted.run d p cfg policy t s (ts ++ more) f = .ok (u,v)) :
    ∃ a w, Hosted.run d p cfg policy t s ts f = .ok (a,w) := by
  induction ts generalizing t s with
  | nil => exact ⟨_,_,rfl⟩
  | cons i tail ih =>
    obtain ⟨⟨t,w⟩,go,ok⟩ := Result.bind_ok ok
    obtain ⟨a,v,done⟩ := ih ok
    exact ⟨a,v,by rw [Hosted.run,go]; exact done⟩

theorem available (done : ∀ ts : List Nat, n ≤ ts.length → All e ts) : e.ready e.start e.initial := by
  intro ts b
  obtain ⟨_,_,_,_,run⟩ := done (ts ++ List.range n) (by simp) (timed b)
  exact earlier run

theorem required (ok : e.ready e.start e.initial) (fresh : ticks.Nodup) (done : All e ticks) (b : Bits) : Returns e b ticks := by
  obtain ⟨t,z,rest,run⟩ := ok.script ticks b
  obtain ⟨f,actual_⟩ := run.restore fresh
  obtain ⟨tag,hs,bs,_,hit⟩ := done (timed f)
  have eq := (Prod.mk.inj (Except.ok.inj (actual_.symm.trans hit))).1
  exact ⟨t,z,rest,run,by rw [eq]; cases tag <;> intro no <;> cases no⟩

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
