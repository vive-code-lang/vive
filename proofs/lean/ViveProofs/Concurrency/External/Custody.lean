-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.Audit

/-! # Conservation on a schedule of locally accounted replies

    An ordinary frame needs the entry capacity bound and the host's
    asset transfers. The arena progress premises already include these
    obligations. Its live store accounts for individual reservations
    and for assets pending in destination cells. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

open Runnable (boot)
open Ownership (Asset)
open Ownership.Arena (pending)

variable {σ : Type} {driver : Driver σ} {bond : σ → Credit} {host : σ} {c : Plan p name src}

/-- Host accounting needed in addition to the local progress premises. -/
def Plan.funded (c : Plan p name src) (bond : σ → Credit) (d : Driver σ)
    (cfg : RunOptions) (policy : RunPolicy) (allow : Admission) (args : Slots) (mem : Memory) (host : σ) (ticks : List Nat) :=
  let (t,w) := boot c.root args mem
  c.method = Method.regular → Asset.capacity.frame args + bond host .capacity ≤ mem.held ∧
    Allows (c.environment cfg policy allow bond) d (fun r s val z => Conserved r (bond s) val (bond z)) t (w,host) ticks

private theorem transfers (h : c.history bond driver cfg policy allow args mem host ticks u v after)
    (paid : c.funded bond driver cfg policy allow args mem host ticks) :
    Allows (c.environment cfg policy allow bond) driver (session p c.names .linear cfg policy allow bond).permits
      (boot c.root args mem).1 ((boot c.root args mem).2,host) ticks := by
  intro xs i ys t s r eq ran seen _ _ ans
  obtain ⟨valid,accounted⟩ := h.allows eq ran seen _ _ ans
  refine ⟨valid,fun _ => ?_⟩
  by_cases ordinary : c.method = .regular
  · exact (paid ordinary).2 eq ran seen _ _ ans
  · exact accounted ordinary

open Ownership in
def Plan.custody (c : Plan p name src) (args : Slots) (m : Memory) (before : Credit)
    (t : Task) (n : Memory) (after : Credit) :=
  let start := fun a : Asset => a.frame args + before a
  let finish := Hosted.total id t after
  match c.method with
  | .regular => Balance start m finish n
  | .linear => Arena.Balance start m finish n ∧ Arena.Linear.Reserved p c.root t n
  | .reserved => Arena.Balance start m finish n ∧ ∀ tags,
      Arena.Scoped.Available tags c.root.decl args m → Arena.Valid p.records tags m →
      ∃ later, Arena.Scoped.Extends m tags n later ∧ Arena.Valid p.records later n ∧
        Arena.Scoped.Reserved p c.root t (Arena.Scoped.remainder tags c.root.decl args m) later n

theorem Plan.conserves (needs : Needs c.method p c.root args mem (bond host))
    (h : c.history bond driver cfg policy allow args mem host ticks u v after)
    (paid : c.funded bond driver cfg policy allow args mem host ticks) :
    c.custody args mem (bond host) u v.memory (bond after) := by
  let local_ := restricted (session p c.names .linear cfg policy allow bond).permits driver
  have answers : Hosted.Respondent p c.names local_ := restricted_respondent
  have accounts : Hosted.Accounted local_ p bond := restricted_accounted (by decide)
  have ran := h.replay (c.starts bond host args mem needs cfg policy allow) (transfers h paid)
  obtain ⟨_,_,_,_,family⟩ := c
  cases family with
  | ordinary scope _ =>
    exact scope.balanced (w := (boot scope.proc args mem).2) needs.1 answers accounts (paid rfl).1 ran
  | linear scope law _ =>
    obtain ⟨_,_,rights,_,balance⟩ := law.parallel (w := (boot scope.root args mem).2) needs.1 needs.2.1
      answers accounts needs.2.2 ran
    exact ⟨balance,rights⟩
  | reserved scope law _ =>
    obtain ⟨typed,_,available,store,funds⟩ := needs
    obtain ⟨_,_,_,_,_,balance⟩ := law.authorized (w := (boot scope.root args mem).2) typed available.initial
      store answers accounts funds ran
    refine ⟨balance,fun tags given valid => ?_⟩
    obtain ⟨later,grown,_,live,_⟩ := law.authorized (w := (boot scope.root args mem).2) typed given.initial
      valid answers accounts funds ran
    exact ⟨later,grown,live.store,live.rights⟩

end ViveProofs.Concurrency.External
