-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.External.State

/-! # Progress up to the next foreign request

    At any selector tick, the program performs an internal step
    or issues one request with a typed argument frame. Each
    permitted reply keeps the new configuration valid. A failed
    step identifies the error returned at its own request. -/
namespace ViveProofs.Concurrency.External
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)
open Hosted (Driver)

variable {σ : Type} {e : Session σ} {s : State σ} {driver : Driver σ}

/-- The precise continuation and its preservation law at a pending request. -/
def Offered (e : Session σ) (i : Nat) (t : Task) (s : State σ) (r : Request) :=
  ∃ path k, Issued e.program s.1 t path r k ∧ e.uses i t s.1 r k ∧ r.typed e.program e.names ∧
    ∀ reply host, e.permits r s.2 reply host → Valid e (k reply).1 ((k reply).2,host)

inductive Next (e : Session σ) (i : Nat) (t : Task) (s : State σ) : Prop where
  | move (seen : e.inspect i t s.1 = .ok (u,z,none))
      (act : e.internal i t s.1 u z) (after : Valid e u (z,s.2))
  | request (seen : e.inspect i t s.1 = .ok (t,s.1,some r)) (query : Offered e i t s r)

theorem Valid.next (valid : Valid e t s) (i : Nat) : Next e i t s := by
  obtain ⟨⟨u,z,req⟩,see⟩ := valid.inspect i
  cases interaction see with
  | local_ move => exact .move see move (valid.internal move)
  | call q use_ => exact .request see ⟨_,_,q,use_,valid.typed use_,fun _ _ ok => valid.reply use_ ok⟩

theorem Next.offered (n : Next e i t s) (seen : e.inspect i t s.1 = .ok (t,s.1,some r)) : Offered e i t s r := by
  cases n with
  | move found => cases found.symm.trans seen
  | request found q => cases found.symm.trans seen; exact q

/-- Quantify only over a reply supplied at this turn. -/
def Honors (e : Session σ) (driver : Driver σ) (i : Nat) (t : Task) (s : State σ) :=
  ∀ r val next, e.inspect i t s.1 = .ok (t,s.1,some r) → r.reply driver s.2 = .ok (val,next) → e.permits r s.2 val next

theorem Next.retains (h : Next e i t s) (ok : Honors e driver i t s) (take : e.step driver i t s = .ok (u,z)) :
    Valid e u z := by
  cases h with
  | move _ act next => cases (act driver s.2).symm.trans take; exact next
  | @request r found call =>
    obtain ⟨_,k,_,use_,_,next⟩ := call
    have step := use_ driver s.2
    cases ans : r.reply driver s.2 <;> simp only [ans,Except.map] at step
    · cases step.symm.trans take
    rename_i pair
    obtain ⟨val,_⟩ := pair
    have post := next _ _ (ok _ _ _ found ans)
    cases pair : k val <;> simp only [pair,applied] at step post
    cases step.symm.trans take
    exact post

theorem Next.failed (h : Next e i t s) :
    e.step driver i t s = .error why ↔ ∃ r, e.inspect i t s.1 = .ok (t,s.1,some r) ∧ r.reply driver s.2 = .error why := by
  constructor
  · intro bad
    cases h with
    | move _ act => cases (act driver s.2).symm.trans bad
    | @request r seen call =>
      obtain ⟨_,_,_,use_,_⟩ := call
      have cause := (use_ driver s.2).symm.trans bad
      cases reply : r.reply driver s.2 <;> simp only [reply,Except.map] at cause
      · cases cause; exact ⟨r,seen,reply⟩
      · contradiction
  · rintro ⟨r,seen,fail⟩
    obtain ⟨_,_,_,use_,_⟩ := h.offered seen
    exact (use_ driver s.2).trans (by rw [fail]; rfl)

end ViveProofs.Concurrency.External
