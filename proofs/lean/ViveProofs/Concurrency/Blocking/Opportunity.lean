-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Locate
import ViveProofs.Concurrency.Blocking.Wait
import ViveProofs.Concurrency.Fairness.Period

/-! # An enabled opportunity in the physical task tree

    Inspecting a priority either selects an internal step or
    identifies a native call. If the effect certificate is closed,
    the live tree has a selection for which an internal step or
    a modeled provider response is enabled. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles Execution)
open Progress (Resources)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Routing (subtree)
open Fairness (Picks period)
open External (Session)

variable {contracts : Effects.Control.Contracts}
variable {σ : Type} {e : Session σ}

def Opportunity (e : Session σ) (env : Handles) (resources : Resources) (i : Nat) (t : Task) (w : World) (contracts : Effects.Control.Contracts := Proc.providerEffect) :=
  (∃ u v, e.inspect i t w = .ok (u,v,none)) ∨
    ∃ who a, ∃ call : Hosted.Request e.program a, Picks i (path who) t ∧ subtree (path who) t = some (.active a) ∧
      e.inspect i t w = .ok (t,w,some (External.describe call w)) ∧ Enabled env resources who call contracts

def Sweeps (allow : Nat → Prop) (t : Task) :=
  ∀ {who part}, subtree (path who) t = some part → phase part = .live → ∃ i, allow i ∧ Picks i (path who) t

theorem sweep (safe : Routing.clean t) : Sweeps (fun _ => True) t :=
  fun h live => ⟨_,trivial,Fairness.assigned safe h live 0⟩

private theorem offer (valid : External.Valid e t (w,host)) (no : ¬Opportunity e env res i t w contracts) :
    ∃ r, e.inspect i t w = .ok (t,w,some r) := by
  cases valid.next i with
  | move seen => exact (no (.inl ⟨_,_,seen⟩)).elim
  | request seen => exact ⟨_,seen⟩

theorem inspect_child (picked : Picks i xs t) (here : subtree xs t = some child)
    (asked : e.inspect i t w = .ok (t,w,some r)) :
    External.inspect e.program e.cfg e.policy (i / period xs) w child (e.admit i) = .ok (child,w,some r) := by
  obtain ⟨next,moved,_,same⟩ := picked.moved here asked
  cases Option.some.inj (here.symm.trans same)
  exact moved

private theorem collected (hit : Hosted.focus xs (.joining a f cut (.returned x lh lb) (.returned y rh rb)) = some a') : False := by
  cases xs with
  | nil => contradiction
  | cons b tail => cases b <;> cases tail <;> simp [Hosted.focus] at hit

private theorem focused (hit : Hosted.focus xs (.active a) = some a') : a = a' := by
  cases xs <;> simp [Hosted.focus] at hit
  exact hit

private theorem no_collect (asked : External.inspect p cfg policy tick w (.joining a f cut (.returned x lh lb) (.returned y rh rb)) admit =
    .ok (u,z,some r)) : False := by
  cases External.interaction asked with
  | call issued _ =>
    obtain ⟨_,_,hit,_⟩ := issued.location
    exact collected hit

theorem describe_call (asked : External.inspect p cfg policy tick w (.active a) admit = .ok (t,z,some r))
    (code : Body p a) : ∃ call : Hosted.Request p a, r = External.describe call w := by
  cases External.interaction asked with
  | call issued _ =>
    obtain ⟨a',_,hit,local_⟩ := issued.location
    cases focused hit
    obtain ⟨call,same,_⟩ := code.request local_
    exact ⟨call,same⟩

private theorem incomplete (ok : Aligned [] t v) (live_ : phase t = .live) : ¬Progress.complete v := by
  cases t with
  | active => exact unfinished ok.running (by intro _ _ bad; cases bad)
  | joining =>
    obtain ⟨_,hit,_⟩ := ok.parked
    exact unfinished hit (by intro _ _ bad; cases bad)
  | returned result _ _ => cases result <;> contradiction

theorem opportunity {cert : Effects.Control.Certificate e.program name contracts}
    (model : Execution cert env symbolic actual) (map : Aligned [] t actual) (codes : Bodies e.program t)
    (valid : External.Valid e t (w,host)) (live_ : phase t = .live) (sweeps : Sweeps allowed t) :
    ∃ i, allowed i ∧ Opportunity e env actual.resources i t w contracts := by
  apply Classical.byContradiction
  intro absent
  have no {i} (h : allowed i) : ¬Opportunity e env actual.resources i t w contracts := fun yes => absent ⟨i,h,yes⟩
  have joins : NoJoin actual := by
    intro _ _ _ _ _ _ here left right
    obtain ⟨_,_,_,_,_,_,_,pick⟩ := map.collect here left right
    obtain ⟨i,yes,turn⟩ := sweeps pick rfl
    obtain ⟨r,asked⟩ := offer valid (no yes)
    exact no_collect (inspect_child turn pick asked)
  apply no_waiting model joins (incomplete map live_)
  intro who x picked
  obtain ⟨a,here,same⟩ := map.worker picked
  have code := codes.subtree here
  obtain ⟨i,yes,turn⟩ := sweeps here rfl
  obtain ⟨r,asked⟩ := offer valid (no yes)
  obtain ⟨req,rfl⟩ := describe_call (inspect_child turn here asked) code
  refine ⟨a,same,code,req,?_⟩
  exact fun enabled => no yes (.inr ⟨who,a,req,turn,here,asked,enabled⟩)

end ViveProofs.Concurrency.Blocking
