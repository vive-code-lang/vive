-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Status

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep (dispatch Tick Path Current Visible)
open Lexical (Request)

def Paused (poll : Poller σ) := ∀ key args mem x, ∃ y, poll key args mem x = .ok (none,y)

theorem Paused.spins (paused : Paused poll) : Spins (poll key args mem) x := by
  apply Vive.Analysis.Infinite.coinduct (live := fun _ => True) True.intro
  intro s _
  obtain ⟨t,go⟩ := paused key args mem s
  exact ⟨t,go,True.intro⟩

variable {src : Lexical.Borrowed.Program} {pol : RunPolicy} {poll : Poller σ} {x z : Store σ}
  {provider_ : Provider.Oracle σ}

private abbrev note (poll : Poller σ) : Lexical.SmallStep.Watch Lexical.SmallStep.Activation (Store σ) :=
  fun _ => (waiting poll).intent

private theorem unchanged (paused : Paused poll) {req : Request}
    (go : dispatch (source src pol provider_) site req args x child z) :
    (dispatch (source src pol (settled poll)) site req args x child z ∧ z.2.2 = x.2.2) ∨ (waiting poll).intent req args x := by
  cases req with
  | foreign => exact .inr paused.spins
  | procedure name loans =>
    left
    refine ⟨go,?_⟩
    obtain ⟨_,_,_,_,_,_,_,_,rfl⟩ := go
    rfl
  | access name mode =>
    left
    refine ⟨go,?_⟩
    obtain ⟨_,⟨_,_,_,eq⟩,_⟩ := go
    exact (congrArg (fun r => r.2.2.2) eq).symm
  | launch scope name =>
    left
    refine ⟨go,?_⟩
    obtain ⟨_,⟨_,rfl⟩,_⟩ := go
    rfl

private theorem tick (paused : Paused poll) (go : Tick (dispatch (source src pol provider_)) c x q z) :
    (Tick (dispatch (source src pol (settled poll))) c x q z ∧ z.2.2 = x.2.2) ∨ Current (note poll) c x := by
  induction go with
  | request ask =>
    rcases unchanged paused ask with ⟨r,eq⟩ | stopped
    · exact .inl ⟨.request r,eq⟩
    · exact .inr (.request stopped)
  | enter _ ih =>
    rcases ih with ⟨r,eq⟩ | stopped
    · exact .inl ⟨.enter r,eq⟩
    · exact .inr (.enter stopped)
  | resume => exact .inl ⟨.resume,rfl⟩
  | loop => exact .inl ⟨.loop,rfl⟩

private theorem first (paused : Paused poll) (path : Path (dispatch (source src pol provider_)) c x q z) :
    Visible (dispatch (source src pol (settled poll))) (note poll) c x ∨ z.2.2 = x.2.2 := by
  induction path with
  | refl => exact .inr rfl
  | cons one rest ih =>
    rcases tick paused one with ⟨same,eq⟩|stopped
    · exact ih.imp (Visible.before same) (·.trans eq)
    · exact .inl (.here stopped)

/-- A change to the supplier state witnesses a native request.
    With an indefinitely waiting provider, the same prefix
    reaches its first such request and remains there. -/
theorem first_request (paused : Paused poll) (done : (source src pol provider_).produces name xs x value z)
    (changed : z.2.2 ≠ x.2.2) : Lexical.SmallStep.Intent.seeks (source src pol (settled poll)) (waiting poll).intent name xs x :=
  (first paused (Lexical.SmallStep.returns_iff.mpr done)).resolve_right changed

end ViveProofs.Scheduling.Admission.Dynamic.External
