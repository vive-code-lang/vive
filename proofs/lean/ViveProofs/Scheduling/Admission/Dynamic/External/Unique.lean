-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Prediction
import ViveProofs.Scheduling.Admission.Dynamic.External.Happens

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
variable {trial : Poller τ} {real : Poller σ} {tested : Hosted.Driver τ} {d : Hosted.Driver σ} {project_ : τ → σ}
  {reason : τ → Option String}

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (fit : aligned c.proc xs)

include c ok service fit

theorem only {x : Store σ} (due : ResolvedBy (c.session d cfg pol xs x.1 x.2.2) x.2.1 xs (resultWidth c.proc) n predicted)
    (known : describes src pol poll name xs x predicted) : describes src pol poll name xs x out ↔ out = predicted := by
  refine ⟨?_,fun eq => eq.symm ▸ known⟩
  intro h
  cases out with
  | returned v z =>
    apply due.only.mp
    obtain ⟨_,_,slots,go,fields⟩ := (c.left_iff (cfg := cfg) ok service).mp h
    exact ⟨_,slots,go,fields⟩
  | failed msg =>
    apply due.only.mp
    obtain ⟨_,bad⟩ := (c.first_error (cfg := cfg) ok service fit).mp h
    exact ⟨_,0,bad⟩
  | ongoing =>
    cases predicted with
    | returned => exact (Infinite.unfinished h ⟨_,_,known⟩).elim
    | failed => exact (Infinite.diagnostic h known).elim
    | ongoing => rfl

end Workers

def OccurredOn (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions)
    (pol : RunPolicy) (xs : Actuals) (x : Store σ) (out : Behavior σ) :=
  AtRoot compiled target fun p q => Happens (Session.boot p cfg pol q (Lexical.Borrowed.callArgs xs (resultWidth q)) x.1 d x.2.2)
    x.2.1 xs (resultWidth q) out

def Prediction (rows : Enumeration.Rows (Output τ)) (project_ : τ → σ) (reason : τ → Option String)
    (b : Bits) (out : Behavior σ) :=
  ∃ choices r v y k, (choices,v,y,k) ∈ rows ∧ b = History.pack choices r ∧ forecast project_ reason v (y,r,k) = out

namespace Translation
variable {α : Type} {src : Result α} {meaning : α → Lexical.Borrowed.Program} {compiled : Result Checked}
  (c : Translation meaning src compiled name target nominal) (ok : c.workers.valid xs)
  (law : Comparison c.graph c.workers.names project_ reason tested d trial real)
  (sync : c.workers.Compatible xs trial)
include c ok law sync

variable (table : (Invocation.mk (src.map meaning) name trial pol xs m h).collect tries fuel = some rows)
  (clear : reason h = none)
include table clear

theorem predicted (predict : Prediction rows project_ reason b out) :
    ∃ n, Meaning (src.map meaning) pol real name xs (m,b,project_ h) out ∧
      Scheduled compiled target d cfg pol xs (m,b,project_ h) n out := by
  obtain ⟨_,r,v,y,k,mem,eq,rfl⟩ := predict
  have response := (Invocation.response_iff _).mpr ⟨_,eq,(Invocation.listed table).mp mem⟩
  obtain ⟨n,a,s⟩ := c.workers.predict (cfg := cfg) ok law sync (x := (m,b,h)) clear ((c.stored _).mp response)
  exact ⟨n,⟨_,c.origin,a⟩,c.at_root.mpr s⟩

/-- The recovered source table is exhaustive for the
    original supplier. A row describes a physical behavior
    exactly when its grant prefix matches the input stream. -/
theorem trial_iff :
    (Meaning (src.map meaning) pol real name xs (m,b,project_ h) out ↔ Prediction rows project_ reason b out) ∧
      (OccurredOn compiled target d cfg pol xs (m,b,project_ h) out ↔ Prediction rows project_ reason b out) := by
  obtain ⟨fit,n,bound⟩ := (c.budget_iff (cfg := cfg) ok sync law.offered).mp ⟨_,_,_,table⟩
  obtain ⟨pre,r,v,y,k,mem,eq,source_,actual_⟩ := c.forecast_all ok law sync table bound clear b
  rw [Scheduled,c.at_root] at actual_
  simp only [Meaning,c.origin,Except.ok.injEq,exists_eq_left'] at source_
  have known : Prediction rows project_ reason b (forecast project_ reason v (y,r,k)) := ⟨pre,r,v,y,k,mem,eq,rfl⟩
  have unique_ := c.workers.only (out := out) (x := (m,b,project_ h)) ok law.service fit actual_ source_
  have row : Prediction rows project_ reason b out ↔ out = forecast project_ reason v (y,r,k) := by
    refine ⟨?_,fun eq => eq.symm ▸ known⟩
    intro choice
    obtain ⟨_,val,_⟩ := c.predicted (cfg := cfg) ok law sync table clear choice
    apply unique_.mp
    simpa only [Meaning,c.origin,Except.ok.injEq,exists_eq_left'] using val
  rw [row,OccurredOn,c.at_root]
  exact ⟨by simpa only [Meaning,c.origin,Except.ok.injEq,exists_eq_left'] using unique_,ResolvedBy.only actual_⟩

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
