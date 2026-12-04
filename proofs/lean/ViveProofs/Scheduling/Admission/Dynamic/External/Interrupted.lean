-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Tracking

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

/-- The real host reports the indicated error after a proper
    prefix of the given schedule. -/
def Interrupted (d : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (policy : RunPolicy) (t : Task) (s : World × σ)
    (bits : Bits) (ticks : List Nat) (msg : String) :=
  ∃ pre i after u z rest, ticks = pre ++ i :: after ∧ Script d p cfg policy t s bits pre u z rest ∧ take d p cfg policy i z u rest = .error msg

def View (project_ : τ → σ) (x : World × τ) := (x.1,project_ x.2)

namespace Test
variable (law : Test p watch_ d project_ reason)
include law

theorem persists (x : Script watch_ p cfg policy t a b ts u v r) (h : reason a.2 = some msg) : reason v.2 = some msg := by
  induction x with
  | nil => exact h
  | cons step _ ih => exact ih ((law.turn step).1 _ h)

theorem earlier (x : Script watch_ p cfg policy t a b ts u v r) (end_ : reason v.2 = none) : reason a.2 = none := by
  cases h : reason a.2
  · rfl
  rw [law.persists x h] at end_
  cases end_

theorem before (x : Script watch_ p cfg policy t a b ts u v r) (end_ : reason v.2 = none) :
    Script d p cfg policy t (View project_ a) b ts u (View project_ v) r := by
  induction x with
  | nil => exact .nil
  | cons step rest ih =>
    have go := (law.turn step).2 (law.earlier (.cons step rest) end_)
    rw [law.earlier rest end_] at go
    exact .cons go (ih end_)

theorem interrupted (x : Script watch_ p cfg policy t a b ts u v r) (start_ : reason a.2 = none) (hit : reason v.2 = some msg) :
    Interrupted d p cfg policy t (View project_ a) b ts msg := by
  induction x with
  | nil => rw [start_] at hit; cases hit
  | @cons i _ _ _ _ middle ys _ _ _ step rest ih =>
    have now := (law.turn step).2 start_
    cases seen : reason middle.2 <;> rw [seen] at now
    · obtain ⟨pre,k,tail,_,_,_,rfl,move,err⟩ := ih seen hit
      exact ⟨i::pre,k,tail,_,_,_,rfl,.cons now move,err⟩
    · cases Option.some.inj ((law.persists rest seen).symm.trans hit)
      exact ⟨[],i,ys,_,_,_,rfl,.nil,now⟩

end Test

end ViveProofs.Scheduling.Admission.Dynamic.External
