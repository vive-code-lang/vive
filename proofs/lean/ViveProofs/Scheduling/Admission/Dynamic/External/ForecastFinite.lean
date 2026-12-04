-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.ForecastLexical

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
variable {trial : Poller τ} {real : Poller σ} {tested : Hosted.Driver τ} {d : Hosted.Driver σ} {project_ : τ → σ}
  {reason : τ → Option String}
open Scheduler (World Task Activation)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy}

open Vive.Compiler.Correspondence.Scheduling (phase)

theorem Received.end_ (r : Received p q d cfg pol xs m h ts vote out)
    (run : (Session.boot p cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) m d h).run ts vote = .ok (t,w)) : phase t ≠ .live := by
  cases out with
  | error => cases run.symm.trans r
  | ok out =>
    obtain ⟨_,_,_⟩ := out
    obtain ⟨_,_,_,_,_,got,_⟩ := r
    rw [(Prod.mk.inj (Except.ok.inj (run.symm.trans got))).1]
    intro bad
    cases bad

namespace Translation
variable {α : Type} {src : Result α} {meaning : α → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (law : Comparison c.graph c.workers.names project_ reason tested d trial real)
  (sync : c.workers.Permutable xs trial)
include c ok law sync
variable {rows : Enumeration.Rows (Output τ)} {tries fuel : Nat} {h : τ} {m : Memory} {pol : RunPolicy} {ts : List Nat}
variable (table : (Invocation.mk (src.map meaning) name trial pol xs m h).collect tries fuel = some rows)
  (clean : reason h = none)
include table clean


theorem forecast_finite (cfg : RunOptions) : Ballots.Finite (c.workers.session d cfg pol xs m (project_ h)) := by
  obtain ⟨_,n,budget⟩ := (c.total_iff (cfg := cfg) ok sync law.offered).mp ⟨_,_,_,table⟩
  rintro ⟨_,states,_,start_,_,go⟩
  obtain ⟨ts,size,path⟩ := go.prefix n
  rw [start_] at path
  obtain ⟨ys,vote,len,run⟩ := path.reproducible
  obtain ⟨_,_,_,received⟩ := c.forecast_vote (ts := ys) ok law sync table clean budget (Nat.le_of_eq (len.trans size).symm) (timed vote)
  exact received.end_ run (go n).1

theorem forecast_terminates : ¬Unbounded (src.map meaning) name real pol xs m (project_ h) ∧
    ¬Running compiled target d cfg pol xs m (project_ h) := by
  have finite := c.forecast_finite ok law sync table clean cfg
  constructor
  · simp only [Unbounded,c.origin,Except.ok.injEq]
    rintro ⟨_,b,rfl,go⟩
    exact finite ⟨b,((c.workers.forever_left ok law.service (c.fitted table)).mp go).endless⟩
  · rw [Running,c.at_root,Dynamic.diverges_iff]
    exact finite

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
