-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Locking.Source
import ViveProofs.Concurrency.Blocking.Window

/-! # Finding an actor that can run

    With no locks held, every acquisition is eligible. Otherwise,
    the exact count identifies an active holder. It cannot request
    another acquisition at its current instruction. Selecting that
    path yields an internal turn or a non-acquiring provider call. -/
namespace ViveProofs.Concurrency.Locking
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Routing (subtree)
open Fairness (Picks)
open Blocking (path Sweeps window)
open External (Session)
open Vive.Compiler.Correspondence.Scheduling (phase)

variable {σ : Type} {e : Session σ} {tab : Table}

theorem Inventory.owner (tree : Inventory tab t n) (some_ : 0 < n) :
    ∃ id a, subtree (path id) t = some (.active a) ∧ Here tab a.frame a.stack true := by
  induction tree with
  | @active held a here =>
    cases held
    · contradiction
    · exact ⟨[],_,rfl,here⟩
  | done => contradiction
  | @joined a f l i r j cut par left right il ir =>
    by_cases pos : 0 < i
    · obtain ⟨id,x,at_,known⟩ := il pos
      exact ⟨true::id,x,at_,known⟩
    · obtain ⟨id,x,at_,known⟩ := ir (by omega)
      exact ⟨false::id,x,at_,known⟩

def Eligible (held : Nat) (r : External.Request) :=
  held = 0 ∨ kind r.declaration ≠ some Kind.acquire

def Enabled (e : Session σ) (n : Nat) (t : Task) (w : World) (i : Nat) :=
  ∀ {r}, e.inspect i t w = .ok (t,w,some r) → Eligible n r

theorem Inventory.offer (tree : Inventory tab t n) (valid : closed e.program tab)
    (all : Blocking.Bodies e.program t) (live : phase t = .live) (choices : Sweeps allowed t) :
    ∃ i, allowed i ∧ Enabled e n t w i := by
  by_cases empty : n = 0
  · obtain ⟨i,ok,_⟩ := choices (who := []) rfl live
    exact ⟨i,ok,fun _ => .inl empty⟩
  obtain ⟨id,a,here,owns⟩ := tree.owner (by omega)
  obtain ⟨i,ok,pick⟩ := choices here rfl
  refine ⟨i,ok,?_⟩
  intro req seen
  have body := all.subtree here
  obtain ⟨call,rfl⟩ := Blocking.describe_call (Blocking.inspect_child pick here seen) body
  obtain ⟨_,k,able,_⟩ := owns.replies valid body call.site call.found call.native
  apply Or.inr
  intro wrong
  cases Option.some.inj (k.symm.trans wrong)
  contradiction

variable {p : Checked} {plan : Plan p name src} {count : σ → Nat} {bond : σ → External.Credit} {driver : Driver σ} {host : σ}

theorem Plan.offer (needs : External.Needs plan.worker.method p plan.worker.root args mem (bond host))
    (start : count host = 0)
    (ran : plan.worker.history bond driver cfg policy allow args mem host ticks t w after)
    (accounted : plan.transfers count bond driver cfg policy allow args mem host ticks)
    (live_ : phase t = .live) (sweep : Sweeps allowed t) :
    ∃ i, allowed i ∧ Enabled (plan.worker.environment cfg policy allow bond) (count after) t w i :=
  (Plan.account needs start ran accounted).offer plan.locks.verified (Blocking.known needs ran) live_ sweep

end ViveProofs.Concurrency.Locking
