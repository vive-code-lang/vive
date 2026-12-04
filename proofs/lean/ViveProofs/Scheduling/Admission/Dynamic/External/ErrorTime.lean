-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Diagnostic

namespace ViveProofs.Scheduling.Admission.Dynamic.External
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

private theorem lone {w v z : World × σ}
    (early : Script d p cfg policy t w b (List.replicate n 0) u v r) (first_ : take d p cfg policy 0 v u r = .error msg)
    (late : Script d p cfg policy t w b (List.replicate k 0) q z a) (next : take d p cfg policy 0 z q a = .error label) :
    n = k ∧ msg = label := by
  induction n generalizing t w b k with
  | zero =>
    cases early
    cases k with
    | zero =>
      cases late
      exact ⟨rfl,Except.error.inj (first_.symm.trans next)⟩
    | succ k => cases late with | cons hit _ => cases first_.symm.trans hit
  | succ n ih =>
    cases early with
    | cons hit rest =>
      cases k with
      | zero => cases late; cases next.symm.trans hit
      | succ k =>
        cases late with
        | cons go tail =>
          cases go.symm.trans hit
          obtain ⟨rfl,eq⟩ := ih rest tail
          exact ⟨rfl,eq⟩

def ErrorAt (e : Session σ) (bits : Bits) (n : Nat) (msg : String) :=
  ∀ ticks i label, FailsAt e bits ticks i label ↔ ticks.length = n ∧ label = msg

open Vive.Compiler.Correspondence
open Lexical.Borrowed (Actuals aligned)

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (law : c.Coherent xs poll) (fit : aligned c.proc xs)

include c ok service law fit

theorem exact_error {x : Store σ} :
    Diagnostic src pol poll name xs x msg ↔ ∃ n, ErrorAt (c.session d cfg pol xs x.1 x.2.2) x.2.1 n msg := by
  refine c.root_iff law NoErrors.absent (fun no ⟨n,r⟩ => c.no_step service fit no
    ((r (List.range n) 0 msg).mpr ⟨by simp,rfl⟩)) ?_
  intro root_
  rw [c.error_time (cfg := cfg) ok service law fit]
  constructor
  · rintro ⟨n,each⟩
    refine ⟨n,fun ticks i label => ⟨?_,fun ⟨len,eq⟩ => eq.symm ▸ each ticks len i⟩⟩
    intro fail
    have solo : outside p := c.solo root_
    have pending := (c.fails fit service solo).mp fail
    have hit := pending.on (ys := List.replicate ticks.length 0) (c.coordinated fit service law) (c.all fit service solo) (by simp)
    obtain ⟨_,_,_,short,err⟩ := (c.fails (i := 0) fit service solo).mpr hit
    obtain ⟨_,_,_,other,bad⟩ := each (List.replicate n 0) (by simp) 0
    exact lone short err other bad
  · rintro ⟨n,all_⟩
    exact ⟨n,fun ticks len i => (all_ ticks i msg).mpr ⟨len,rfl⟩⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
