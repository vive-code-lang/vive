-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.IssuedAt
import ViveProofs.Scheduling.Admission.Dynamic.Arrival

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
open Serial (current)
variable {e : Session σ} {poll : Poller σ} {ys : List Nat} {x : Store σ}

/-- Any active root frame occurs at the same time on every
    other worker order for the selected grant stream. -/
theorem At.on (go : At e bits xs f stack x) (ok : Consistent e poll) (all : e.AllOrders) (time : ys.length = xs.length) :
    At e bits ys f stack x := by
  obtain ⟨a,w,path,rfl,rfl,mem⟩ := go
  obtain ⟨t,s,r,new_,same⟩ := ok.same_index (t := .active a) all True.intro rfl path time
  apply from_snapshot new_
  change snapshot t s r = current _ _ (w.memory,x.2) at same
  rwa [mem] at same

theorem Probes.on (go : Probes e watch bits xs) (ok : Consistent e poll) (all : e.AllOrders)
    (time : ys.length = xs.length) : Probes e watch bits ys := by
  obtain ⟨f,ks,x,act,called⟩ := go
  exact ⟨f,ks,x,act.on ok all time,called⟩

open Vive.Compiler.Correspondence
open Lexical.Borrowed (Actuals aligned)
open Lexical.SmallStep.Intent (seeks)

namespace Workers
variable {src : Lexical.Borrowed.Program} {p : Checked} {name target : String} {nominal : Bool} {xs : Actuals} {σ : Type}
  {d : Hosted.Driver σ} {poll : Poller σ} (c : Workers src p name target nominal) (ok : c.valid xs)
  (service : Supplies p c.names d poll) (yes : Runnable.Accepts p c.names d) (law : independent p) (fit : aligned c.proc xs)

include c ok service yes law fit

theorem positions {x : Store σ} (watch : Wants σ) :
    seeks (source src pol (settled poll)) (during poll watch).intent name xs x ↔
      ∃ n, ∀ ticks : List Nat, ticks.length = n → Probes (c.session d cfg pol xs x.1 x.2.2) watch x.2.1 ticks := by
  rw [c.probes_left (cfg := cfg) ok service yes (independent.outside law) fit]
  constructor
  · rintro ⟨n,found⟩
    exact ⟨n,fun ticks time => found.on (c.consistent fit service yes law) (Session.allOrders (c.available fit service.replies yes))
      (by simpa using time)⟩
  · rintro ⟨n,time⟩
    exact ⟨n,time _ (by simp)⟩

theorem probe_iff {x : Store σ} (watch : Wants σ) :
    seeks (source src pol (settled poll)) (during poll watch).intent name xs x ↔
      ∃ ticks, Probes (c.session d cfg pol xs x.1 x.2.2) watch x.2.1 ticks := by
  rw [c.positions (cfg := cfg) ok service yes law fit]
  constructor
  · rintro ⟨n,done⟩
    exact ⟨List.range n,done _ (by simp)⟩
  · rintro ⟨ts,past⟩
    exact ⟨ts.length,fun _ same => past.on (c.consistent fit service yes law) (Session.allOrders (c.available fit service.replies yes)) same⟩

end Workers

end ViveProofs.Scheduling.Admission.Dynamic.External
