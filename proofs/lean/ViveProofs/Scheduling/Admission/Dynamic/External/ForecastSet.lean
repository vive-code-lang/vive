-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.ForecastOrder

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


private theorem hold {s z : World × σ} (done : Hosted.run d p cfg pol t s ts vote = .ok (.returned result_ hs bs,z)) :
    Hosted.run d p cfg pol t s (ts ++ ys) vote = .ok (.returned result_ hs bs,z) := by
  induction ts generalizing t s with
  | nil =>
    cases done
    induction ys with
    | nil => rfl
    | cons i ls ih => exact ih
  | cons i ts ih =>
    obtain ⟨⟨_,_⟩,one,tail⟩ := Result.bind_ok done
    rw [List.cons_append,Hosted.run,one]
    exact ih tail

theorem Received.longer (got : Received p q d cfg pol xs m h ts vote out) (extra : List Nat) :
    Received p q d cfg pol xs m h (ts ++ extra) vote out := by
  cases out with
  | error =>
    obtain ⟨pre,i,rest,_,_,rfl,before,bad⟩ := run_failed.mp got
    exact run_failed.mpr ⟨pre,i,rest ++ extra,_,_,by simp,before,bad⟩
  | ok x =>
    obtain ⟨_,_,_⟩ := x
    obtain ⟨fit,slots,ls,bs,w,run,fields⟩ := got
    exact ⟨fit,slots,ls,bs,w,hold run,fields⟩

def ReportsAt (compiled : Result Checked) (target : String) (d : Hosted.Driver σ) (cfg : RunOptions)
    (pol : RunPolicy) (xs : Actuals) (m : Memory) (h : σ) (out : Result (Output σ)) :=
  AtRoot compiled target fun p q => ∃ ts vote, Received p q d cfg pol xs m h ts vote out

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


theorem forecast_set :
    out ∈ possibilities rows project_ reason ↔ ReportsAt compiled target d cfg pol xs m (project_ h) out := by
  obtain ⟨_,n,budget⟩ := (c.total_iff (cfg := cfg) ok sync law.offered).mp ⟨_,_,_,table⟩
  rw [ReportsAt,c.at_root]
  constructor
  · intro mem
    obtain ⟨voter,r⟩ := (c.forecast_order (ts := List.range n) ok law sync table clean budget (by simp) List.nodup_range).mp mem
    exact ⟨_,voter,r⟩
  · rintro ⟨ticks,vote,seen_⟩
    obtain ⟨x,mem,_,answer⟩ := c.forecast_vote (ts := ticks ++ List.range n) ok law sync table clean budget (by simp) vote
    exact List.mem_map.mpr ⟨x,mem,answer.unique (seen_.longer _)⟩

end Translation

end ViveProofs.Scheduling.Admission.Dynamic.External
