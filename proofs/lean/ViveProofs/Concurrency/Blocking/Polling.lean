-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Progress

/-! # Suspensions before the next productive visit

    A suspension keeps the task and world, including the tree
    topology. The host may change its own state. The polling law
    preserves its relation to the modeled resources across such
    changes and supplies an answer to a request that is enabled. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles)
open Progress (Resources)
open External (Session History)

variable {σ : Type} {e : Session σ} {driver : Hosted.Driver σ} {host : σ} {rel : Relation σ}

def Suspends (e : Session σ) (driver : Hosted.Driver σ) (t : Task) (w : World) (i : Nat) (host next : σ) :=
  ∃ r, e.inspect i t w = .ok (t,w,some r) ∧ r.reply driver host = .ok (none,next) ∧ e.permits r host none next

theorem Suspends.history (wait : Suspends e driver t w i host next) : History e driver t (w,host) [i] t (w,next) := by
  obtain ⟨_,seen,ans,ok⟩ := wait
  refine .step ?_ ?_ .empty
  · intro _ _ _ hit other
    cases seen.symm.trans hit
    cases ans.symm.trans other
    exact ok
  · cases External.interaction seen with
    | call issued uses =>
      rw [External.Session.step,uses,ans]
      simp [External.applied,Except.map,issued.suspended]

inductive Delayed (e : Session σ) (driver : Hosted.Driver σ) (t : Task) (w : World) : σ → List Nat → σ → Prop where
  | empty : Delayed e driver t w before [] before
  | step (pause : Suspends e driver t w i before next)
      (more : Delayed e driver t w next rest after) : Delayed e driver t w before (i::rest) after

theorem Delayed.history (delayed : Delayed e driver t w host ticks after) : History e driver t (w,host) ticks t (w,after) := by
  induction delayed with
  | empty => exact .empty
  | step wait _ ih => exact wait.history.append ih

structure Poll (e : Session σ) (driver : Hosted.Driver σ) (env : Handles) (rel : Relation σ)
    (res : Resources) (t : Task) (w : World) (i : Nat) (host : σ) : Prop where
  responds : Responsive e driver env res i t w host
  reply : ∀ {r}, e.inspect i t w = .ok (t,w,some r) → r.delivers e driver host
  preserves : ∀ {next}, Suspends e driver t w i host next → rel next res

def Polls (e : Session σ) (driver : Hosted.Driver σ) (env : Handles) (rel : Relation σ)
    (t : Task) (w : World) (host : σ) (ticks : List Nat) :=
  ∀ {xs i ys next res}, ticks = xs++i::ys → Delayed e driver t w host xs next → rel next res →
    Poll e driver env rel res t w i next

theorem Polls.tail (poll : Polls e driver env rel t w host (i::ticks))
    (paused : Suspends e driver t w i host next) : Polls e driver env rel t w next ticks := by
  intro xs j ys z _ eq delay hr
  exact poll (xs := i::xs) (ys := ys) (by simp [eq]) (.step paused delay) hr

theorem Poll.next (poll : Poll e driver env rel res t w i host) (valid : External.Valid e t (w,host))
    (local_ : Waiting.blocked e.cfg w.protocols t i = false) :
    Executes e driver i t w host ∨ ∃ next, Suspends e driver t w i host next := by
  cases valid.next i with
  | move seen => exact .inl (Opportunity.executed (.inl ⟨_,_,seen⟩) poll.responds local_)
  | request seen =>
    obtain ⟨val,next,ans,ok⟩ := poll.reply seen
    cases val
    · exact .inr ⟨next,_,seen,ans,ok⟩
    · exact .inl (delivered seen ans ok local_)

def Serves (e : Session σ) (driver : Hosted.Driver σ) (t : Task) (w : World) (host : σ) (ticks : List Nat) :=
  ∃ xs i ys next, ticks = xs ++ i::ys ∧ Delayed e driver t w host xs next ∧ Executes e driver i t w next

theorem Polls.serves (polls : Polls e driver env rel t w host ticks) (same : rel host res)
    (valid : External.Valid e t (w,host)) (local_ : ∀ i, Waiting.blocked e.cfg w.protocols t i = false)
    (enabled : ∃ i ∈ ticks, Opportunity e env res i t w) : Serves e driver t w host ticks := by
  induction ticks generalizing host with
  | nil => obtain ⟨i,mem,_⟩ := enabled; contradiction
  | cons i tail ih =>
    have poll := polls (xs := []) rfl .empty same
    obtain ⟨turn,mem,offer⟩ := enabled
    rcases List.mem_cons.mp mem with rfl | later
    · exact ⟨[],_,_,_,rfl,.empty,offer.executed poll.responds (local_ _)⟩
    rcases poll.next valid (local_ i) with done | ⟨next,pause⟩
    · exact ⟨[],i,tail,host,rfl,.empty,done⟩
    obtain ⟨xs,j,ys,fin,rfl,wait,execute⟩ :=
      ih (polls.tail pause) (poll.preserves pause) (pause.history.valid valid) ⟨turn,later,offer⟩
    exact ⟨i::xs,j,ys,fin,rfl,.step pause wait,execute⟩

end ViveProofs.Concurrency.Blocking
