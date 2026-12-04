-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Deadline.Measure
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


def Returns (e : Session σ) (b : Bits) (ticks : List Nat) := ∃ tag m r, e.Finished b ticks tag m r

def All (e : Session σ) (ticks : List Nat) := ∀ f, Stops (e.run ticks f)

abbrev Budget (e : Session σ) := Threshold (All e)

theorem enough (ok : e.Model) (finished : ∀ b, Returns e b ticks) : All e ticks := by
  intro vote
  obtain ⟨_,_,raw⟩ := ok.available.all ticks vote
  obtain ⟨b,actual_⟩ := scripted raw (fun _ => true)
  obtain ⟨_,_,_,_,_,_,done,_⟩ := finished b
  have same := (Prod.mk.inj (actual_.unique done)).1
  exact ⟨_,_,_,_,same ▸ raw⟩

theorem required (ok : e.Model) (fresh : ticks.Nodup) (done : All e ticks) (b : Bits) : Returns e b ticks := by
  obtain ⟨t,z,rest,run⟩ := ok.available.script ticks b
  obtain ⟨f,actual_⟩ := run.restore fresh
  obtain ⟨tag,hs,bs,_,hit⟩ := done (timed f)
  have eq := (Prod.mk.inj (Except.ok.inj (actual_.symm.trans hit))).1
  have end_ : phase t ≠ .live := by rw [eq]; cases tag <;> intro no <;> cases no
  obtain ⟨_,result_⟩ := ok.stopped run end_
  exact ⟨_,_,_,result_⟩

def Span (e : Session σ) (pre : List Bool) (n : Nat) := ∃ tag m, e.Exact (pack pre marker) n tag m marker

theorem Span.lower (known : Span e pre k) (done : Returns e (pack pre marker) ticks) : k ≤ ticks.length := by
  obtain ⟨_,_,expected⟩ := known
  obtain ⟨_,_,_,hit⟩ := done
  exact ((expected _ _ _ _).mp hit).1

theorem Span.works (run : Span e pre k) (ok : e.Stable) (tail : Bits) (le : k ≤ ticks.length) :
    Returns e (pack pre tail) ticks := by
  obtain ⟨_,_,exact_⟩ := run
  have observed := (History.observed_iff (ts := List.range k) List.nodup_range).mpr (exact_.complete (by simp))
  obtain ⟨_,size,again⟩ := ok.timing (observed.finished tail)
  rw [List.length_range] at size
  exact ⟨_,_,_,again.complete (Nat.le_trans size le)⟩

theorem span_iff (ok : e.Model) (known : ∃ n, Span e pre n) :
    clock e (pack pre marker) ticks = some k ↔ Span e pre k ∧ k ≤ ticks.length := by
  constructor
  · intro read
    obtain ⟨n,tag,m,exact_⟩ := known
    obtain ⟨rfl,len⟩ := (measured ok exact_).mp read
    exact ⟨⟨tag,m,exact_⟩,len⟩
  · rintro ⟨⟨_,_,time⟩,len⟩
    exact (measured ok time).mpr ⟨rfl,len⟩

end ViveProofs.Scheduling.Admission.Dynamic.Deadline
