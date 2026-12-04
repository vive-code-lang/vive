-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Times
import ViveProofs.Scheduling.Admission.Dynamic.External.Retained

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Confluence (job Thread Job)
open ViveProofs.Concurrency.Interference (Move Clean Crosses Commute Flexible Independent Chain Normal)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy} {α σ : Type}
variable {F : Family α} [Inhabited α] {g : Poller σ}

open Interference.Choices (step Free possible)
variable {r : Interference.Source}

open Deadline (Returns)
open History (pack marker)

theorem Agrees.self (s : List α) : Agrees s s := by
  induction s with
  | nil => trivial
  | cons _ _ ih => exact ⟨rfl,ih⟩

private theorem increase (eq : Agrees xs ys) (hit : Returns (system r (strict F) xs) b ts) : Returns (boot r F ys) b ts := by
  obtain ⟨_,⟨_,_⟩,_,go,end_⟩ := hit
  obtain ⟨_,path⟩ := extend eq go
  exact ⟨_,_,_,path,end_⟩

private theorem decrease (larger : Returns (system r (strict F) xs) b (ts ++ ys))
    (hit : Returns (boot r F xs) b ts) : Returns (system r (strict F) xs) b ts := by
  obtain ⟨_,_,_,path,_⟩ := larger
  obtain ⟨t,⟨w,x⟩,tail,pre,_⟩ := split_path path
  obtain ⟨_,real⟩ := extend (Agrees.self xs) pre
  obtain ⟨_,_,_,go,end_⟩ := hit
  exact ⟨_,_,_,pre,(Prod.mk.inj (real.unique go)).1.symm ▸ end_⟩

theorem required_time (known : Complete r F batch) (high : Maximum r F batch n) :
    CompleteAt r F (List.replicate k 0) ↔ n ≤ k := by
  constructor
  · intro all
    obtain ⟨⟨xs,bs⟩,_,limit⟩ := high.1
    have full_ := (Deadline.Serial.returns limit marker).mpr (show n ≤ k+n by omega)
    rw [←List.replicate_append_replicate] at full_
    exact (Deadline.Serial.returns limit marker).mp (decrease full_ (all xs (pack bs marker)))
  · intro le xs b
    obtain ⟨⟨pre,bs⟩,mem,pass,tail,rfl⟩ := known.covers xs b
    obtain ⟨j,lt,span⟩ := high.2 _ mem
    exact increase pass ((Deadline.Serial.returns span tail).mpr (Nat.le_trans lt le))

theorem sharp (c : Workers src p name target nominal) (fit : aligned c.proc xs) (members : Valid F p c.names)
    (plan : c.Protected xs) (known : Complete (origin c cfg pol xs m) F batch) (high : Maximum (origin c cfg pol xs m) F batch n) :
    Budget (origin c cfg pol xs m) F n := by
  have ok := support (cfg := cfg) (pol := pol) (m := m) c fit members
  have free := movable (cfg := cfg) (pol := pol) (m := m) c fit members plan
  constructor
  · intro ts len
    have all := (required_time known high).mpr len
    exact universal c fit members (shift ok free (by simp) all)
  · intro ts fresh all
    apply (required_time known high).mp
    exact shift ok free (by simp) (required c fit members all fresh)

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
