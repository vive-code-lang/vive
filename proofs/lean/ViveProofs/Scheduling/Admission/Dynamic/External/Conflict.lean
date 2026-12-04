-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Retained
import ViveProofs.Scheduling.Admission.Dynamic.External.Infinite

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
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {trial : Poller τ} {real : Poller σ} {watch_ : Hosted.Driver τ}
  {project_ : τ → σ} {reason : τ → Option String}

namespace Interrupted
variable {i : Nat}

private theorem head (h : Interrupted d p cfg policy t s b (i::ts) msg) :
    take d p cfg policy i s t b = .error msg ∨
      ∃ u v, take d p cfg policy i s t b = .ok (u,v) ∧ Interrupted d p cfg policy u v (b.next (asked i t)) ts msg := by
  obtain ⟨xs,k,ys,_,_,_,eq,path,err⟩ := h
  cases xs with
  | nil => cases eq; cases path; exact .inl err
  | cons _ rest =>
    cases eq
    cases path with
    | cons one more => exact .inr ⟨_,_,one,rest,k,ys,_,_,_,rfl,more,err⟩

theorem impossible (h : Interrupted d p cfg policy t s b [] msg) : False := by
  obtain ⟨xs,k,ys,_,_,_,eq,_⟩ := h
  cases xs <;> cases eq

theorem conflicts (h : Interrupted d p cfg policy t s b ts msg) (path : Script d p cfg policy t s b ts u v r) : False := by
  induction path with
  | nil => exact h.impossible
  | cons one _ ih =>
    rcases h.head with err | ⟨_,_,go,tail⟩
    · cases one.symm.trans err
    · cases one.symm.trans go
      exact ih tail

theorem unique (h : Interrupted d p cfg policy t s b ts msg) (k : Interrupted d p cfg policy t s b ts alt) : msg = alt := by
  induction ts generalizing t s b with
  | nil => exact h.impossible.elim
  | cons _ ts ih =>
    rcases h.head with x|⟨_,_,x,h⟩ <;> rcases k.head with y|⟨_,_,y,k⟩
    all_goals cases x.symm.trans y
    · rfl
    · exact ih h k

end Interrupted

variable {e : Session σ}

theorem FailsAt.extended (r : FailsAt e bits ts i msg) (extra : List Nat) : AtError e bits (ts ++ i :: extra) msg := by
  obtain ⟨_,_,_,path,err⟩ := r
  exact ⟨ts,i,extra,_,_,_,rfl,path,err⟩

theorem Exact.succeeds (due : Exact e bits n out z_) (bad : FailsAt e bits ts i msg) : False := by
  obtain ⟨_,_,_,go,_⟩ := due.ready (ticks := ts ++ i :: List.range n) (by simp; omega)
  exact Interrupted.conflicts (bad.extended (List.range n)) go

namespace Urgent
variable (r : Urgent e bits n msg)
include r

theorem seen : ∃ ts i, FailsAt e bits ts i msg := by
  obtain ⟨_,_,hit⟩ := AtError.first (i := 0) (n := n) (r _ (by simp))
  exact ⟨_,_,hit⟩

theorem finite : ¬e.endless bits := by
  rintro ⟨path,choices,start_,grant_,go⟩
  obtain ⟨ts,len,run⟩ := go.prefix n
  rw [start_,grant_] at run
  exact Interrupted.conflicts (r ts (Nat.le_of_eq len.symm)) run

theorem rejected (other : Finished e bits ts out x) : False := by
  obtain ⟨_,_,_,path,_⟩ := other
  exact Interrupted.conflicts (r (ts ++ List.range n) (by simp)) (path.append idle)

theorem label (bad : FailsAt e bits ts i msg') : msg' = msg :=
  Interrupted.unique (bad.extended (List.range n)) (r _ (by simp; omega))

end Urgent

end ViveProofs.Scheduling.Admission.Dynamic.External
