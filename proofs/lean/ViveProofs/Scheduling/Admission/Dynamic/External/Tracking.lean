-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Priority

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

def Signals (reason : τ → Option String) (s t : τ) (actual : Result α) (wanted : α) :=
  (∀ msg, reason s = some msg → reason t = some msg) ∧
  (reason s = none → actual = (reason t).elim (.ok wanted) .error)

theorem Signals.local_ : Signals reason s_ s_ (.ok r) r := ⟨fun _ => id,fun no => by rw [no]; rfl⟩

theorem Signals.map {r : Result α} (h : Signals reason s_ t r x) (f : α → β) :
    Signals reason s_ t (r.map f) (f x) := by
  refine ⟨h.1,fun start => ?_⟩
  rw [h.2 start]
  cases reason t <;> rfl

/-- The trial run agrees with each genuine reply up to the
    first diagnostic. Its state remembers that message and
    may give arbitrary replies from then on. -/
def TracksError (project_ : τ → σ) (reason : τ → Option String) (trial : Poller τ) (real : Poller σ) :=
  ∀ leaf args m x val y, trial leaf args m x = .ok (val,y) →
    Signals reason x y (real leaf args m (project_ x)) (val,project_ y)

private theorem callee (h : ViveProofs.Concurrency.External.Issued p w task path r k) :
    ∃ name q leaf, Machine.findProc p name = .ok q ∧ q.decl.nativeLeaf = some leaf ∧ r.declaration = q.decl := by
  induction h with
  | here _ _ found native => exact ⟨_,_,_,found,native,rfl⟩
  | nested _ _ ih => exact ih

structure Test (p : Checked) (tested : Hosted.Driver τ) (actual : Hosted.Driver σ) (project_ : τ → σ) (reason : τ → Option String) : Prop where
  call : ∀ {w t path r k}, ViveProofs.Concurrency.External.Issued p w t path r k → ∀ x val y, r.reply tested x = .ok (val,y) →
    Signals reason x y (r.reply actual (project_ x)) (val,project_ y)

theorem TracksError.test (law : TracksError project_ reason trial real) (left : Linked p watch_ trial) (right : Linked p d real) :
    Test p watch_ d project_ reason where
  call := by
    intro w t path r k call x val y hit
    obtain ⟨_,q,leaf,found,native,eq⟩ := callee call
    unfold ViveProofs.Concurrency.External.Request.reply at *
    rw [eq,left found native] at hit
    rw [eq,right found native]
    exact law _ _ _ _ _ _ hit

theorem Test.turn (tracked : Test p watch_ d project_ reason) (ran : take watch_ p cfg policy i (w,h) t bits = .ok (u,v,k)) :
    Signals reason h k (take d p cfg policy i (w,project_ h) t bits) (u,v,project_ k) := by
  obtain ⟨⟨_,_,_⟩,look⟩ := ViveProofs.Concurrency.External.probe ran
  cases ViveProofs.Concurrency.External.interaction look with
  | local_ go =>
    change Hosted.step watch_ _ _ _ _ _ _ _ = _ at ran
    unfold take
    rw [go watch_ h] at ran
    rw [go d (project_ h)]
    cases ran
    exact .local_
  | @call _ r cont issued run =>
    change Hosted.step watch_ _ _ _ _ _ _ _ = _ at ran
    unfold take
    rw [run watch_ h] at ran
    rw [run d (project_ h)]
    cases give : r.reply watch_ h <;> rw [give] at ran
    · contradiction
    rename_i hit
    obtain ⟨val,x⟩ := hit
    have agrees := tracked.call issued h val x give
    cases ran
    exact agrees.map (Hosted.Invocation.applied cont)

end ViveProofs.Scheduling.Admission.Dynamic.External
