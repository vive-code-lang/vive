-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Contract

/-! # One actual hosted selection at an active leaf

    The interpreter first tries its ordinary handler, including
    dispatch admission. A provider invocation supplies exactly
    the prepared arguments and the original shared memory. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Execution)
open Vive.Runtime.Service (RunOptions)

variable {contracts : Effects.Control.Contracts}
variable {σ : Type} {p : Checked} {cert : Effects.Control.Certificate p name contracts} {a : Activation}
  {driver : Hosted.Driver σ} {rel : Relation σ}

private def Selected (driver : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (a : Activation) (w : World) (host : σ)
    (t : Task) (v : World) (after : σ) :=
  (host = after ∧ ∃ policy, Reference.Scheduler.active p cfg policy a w = .ok (t,v)) ∨
    ∃ req : Hosted.Request p a, ∃ val, (External.describe req w).reply driver host = .ok (val,after) ∧
      External.resume a w req.xs req.parents req.yes req.no val = (t,v)

private theorem event (code : Body p a) (act : Hosted.Activity driver p cfg policy a w host t v after) :
    Selected driver p cfg a w host t v after := by
  cases act with
  | ordinary run => exact .inl ⟨rfl,_,run⟩
  | waiting site prepared found native reply =>
    obtain ⟨req,eq,k⟩ := code.request (External.Issued.here (w := w) site prepared found native)
    exact .inr ⟨req,none,by rw [←eq]; exact reply,by rw [←k]; rfl⟩
  | returned site prepared found native reply =>
    obtain ⟨req,eq,k⟩ := code.request (External.Issued.here (w := w) site prepared found native)
    exact .inr ⟨req,_,by rw [←eq]; exact reply,by rw [←k]; rfl⟩

private theorem selected (code : Body p a) (ran : Hosted.select driver p cfg policy admit a (w,host) = .ok (t,v,after)) :
    Selected driver p cfg a w host t v after := by
  have regular (run : Hosted.advance driver p cfg policy a (w,host) = .ok (t,v,after)) :
      Selected driver p cfg a w host t v after := by
    change (Hosted.observe _ _ _ _ _ _ _).map _ = _ at run
    unfold Except.map at run
    split at run <;> try contradiction
    rename_i r _
    have act := r.property
    rw [Except.ok.inj run] at act
    exact event code act
  unfold Hosted.select at ran
  split at ran
  · split at ran
    · unfold Except.map at ran
      split at ran <;> try contradiction
      rename_i val ok
      obtain ⟨_,_⟩ := val
      cases ran
      exact .inl ⟨rfl,_,ok⟩
    · exact regular ran
  · exact regular ran

theorem active (model : Execution cert env s state) (map : Aligned who (.active a) state) (code : Body p a)
    (related : rel host state.resources) (allowed : OnCall (contract cert env rel) driver who i (.active a) w host)
    (take : Hosted.select driver p cfg policy admit a (w,host) = .ok (next,v,after)) :
    Follows cert env rel who state next after := by
  rcases selected code take with ⟨rfl,policy,move⟩ | ⟨req,val,invoked,k⟩
  · exact ⟨_,related,worker model map code move⟩
  · obtain ⟨valid,law⟩ := allowed.here req invoked
    have result := exchange model map code related req law valid
    rwa [k] at result

end ViveProofs.Concurrency.Blocking
