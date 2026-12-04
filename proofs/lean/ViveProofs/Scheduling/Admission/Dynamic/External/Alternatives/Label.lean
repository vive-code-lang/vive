-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Tape

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Confluence (job Thread Job)
open ViveProofs.Concurrency.Interference (Move Clean Crosses Commute Flexible Independent Chain Normal)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy} {α σ : Type}
variable {F : Family α} [Inhabited α] {g : Poller σ}

open Interference.Choices (step)
open Ballots (view operation)

abbrev actions (p : Checked) (cfg : RunOptions) (pol : RunPolicy) (F : Family α) (i : Bool × α) := operation p cfg pol (F i.2) i.1

def dropState (v : Job × Memory × σ) := (v.1,v.2.1,())

theorem erased (a : Thread) (xs : List α) :
    (operation p cfg pol (tape F) b a (m,xs)).map dropState = operation p cfg pol (F (xs.headD default)) b a (m,()) := by
  unfold operation Engine.action
  simp only [Engine.ask,Ballots.voting]
  cases ask_ : Provider.Replay.request? p a.frame with
  | none =>
    change ((Interference.advance p cfg (mode pol a.frame (Ballots.fixed b)) a m).map _).map dropState =
      (Interference.advance p cfg (mode pol a.frame (Ballots.fixed b)) a m).map _
    cases Interference.advance p cfg (mode pol a.frame (Ballots.fixed b)) a m <;> rfl
  | some q =>
    change ((Engine.query q (tape F) a.stack m xs).map _).map _ =
      (Engine.query q (F (xs.headD default)) a.stack m ()).map _
    unfold Engine.query tape
    cases F _ _ _ _ () with
    | error => rfl
    | ok val => obtain ⟨_,⟨⟩⟩ := val; rfl

abbrev point (t : Task) (w : World) := view t (w,())

theorem projected (xs : List α) (h : Move (operation p cfg pol (tape F) b) i t (m,xs) u (n,ys)) :
    Move (actions p cfg pol F (b,xs.headD default)) i t (m,()) u (n,()) := by
  apply h.translate
  · intro a v go
    change operation p cfg pol _ b _ _ = _
    rw [←erased,go]; rfl
  · intro eq
    rw [(Prod.mk.inj eq).1]

theorem forward {e : Session (List α)} (model : Model e (tape F)) (loc : e.Seen t (w,xs)) (on : phase t = .live)
    (go : e.step i (w,xs) t b = .ok (u,y,ys)) :
    step (actions e.graph e.cfg e.policy F) i (b 0,xs.headD default) (point t w) (point u y) :=
  projected xs (Ballots.forward model loc on go)

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
