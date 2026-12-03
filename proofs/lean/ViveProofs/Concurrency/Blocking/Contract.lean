-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Blocking.Response
import ViveProofs.Concurrency.Fairness.Period

/-! # The obligation at the actual selected request

    A checked request on the selected path gives exactly the
    invocation observed by the probing driver. The effect law
    therefore applies only to that invocation and its reply. -/
namespace ViveProofs.Concurrency.Blocking
open Vive.Core
open Effects
open Effects.Progress (Actor Actors Cursor)
open Effects.Control (Live)
open Reference.Scheduler (Task Activation World)

open Reference.Interleaving
open Effects.Control (Handles)
open Fairness (Picks period)
open Routing (subtree)
open Vive.Compiler.Correspondence.Scheduling (turn)
open External (Session)

variable {contracts : Effects.Control.Contracts}
variable {σ : Type} {e : Session σ} {p : Checked} {d : Hosted.Driver σ}

theorem submitted (sel : Picks i xs t) (at_ : subtree xs t = some (.active a)) (req : Hosted.Request e.program a) :
    e.inspect i t w = .ok (t,w,some (External.describe req w)) := by
  have ran : Hosted.step External.listen e.program e.cfg e.policy (i / period xs) (w,none) (.active a) (e.admit i) =
      .ok (.active a,w,some (External.describe req w)) :=
    External.submits req External.listen none
  unfold External.Session.inspect External.inspect Hosted.step
  unfold Hosted.step at ran
  rw [sel.visit at_,ran]
  simp only [Except.map,Fairness.restore,Fairness.place_same at_]

abbrev Rule (p : Checked) (σ : Type) :=
  Actor → {a : Activation} → Hosted.Request p a → World → σ → External.Answer → σ → Prop

def OnCall (rule : Rule p σ) (driver : Hosted.Driver σ) (who : Actor) (i : Nat) (t : Task) (w : World) (host : σ) :=
  ∀ {id a} (req : Hosted.Request p a) {val after}, Picks i (path id) t → subtree (path id) t = some (.active a) →
    (External.describe req w).reply driver host = .ok (val,after) → rule (who++id) req w host val after

variable {rule : Rule p σ}

theorem OnCall.here (h : OnCall rule d who i (.active a) w host) (call : Hosted.Request p a)
    (got : (External.describe call w).reply d host = .ok (val,after)) : rule who call w host val after := by
  simpa only [List.append_nil] using h (id := []) call True.intro rfl got

theorem OnCall.left (h : OnCall rule d who i (.joining a f cut l r) w host) (sel : turn i l r = .child .left) :
    OnCall rule d (who++[true]) (i/2) l w host := by
  intro id a req val after sub loc reply
  simpa only [List.append_assoc,List.singleton_append] using h (id := true::id) req ⟨sel,sub⟩ loc reply

theorem OnCall.right (h : OnCall rule d who i (.joining a f cut l r) w host) (sel : turn i l r = .child .right) :
    OnCall rule d (who++[false]) (i/2) r w host := by
  intro id a req val after sub loc reply
  simpa only [List.append_assoc,List.singleton_append] using h (id := false::id) req ⟨sel,sub⟩ loc reply

def models (cert : Effects.Control.Certificate p name contracts) (env : Handles) (rel : Relation σ) : Rule p σ :=
  fun actor _ req _ host reply after => Agrees cert env rel actor req host reply after

def contract (cert : Effects.Control.Certificate p name contracts) (env : Handles) (rel : Relation σ) : Rule p σ :=
  fun actor _ req w host reply after => (External.describe req w).valid p reply ∧ Agrees cert env rel actor req host reply after

theorem contract_holds {cert : Effects.Control.Certificate p name contracts} {rel : Relation σ}
    (model : OnCall (models cert env rel) d [] i t w host)
    (actual : External.Honors (External.session p names method cfg policy admit bond) d i t (w,host)) :
    OnCall (contract cert env rel) d [] i t w host := by
  intro id a req val after sel at_ got
  have asked := submitted (e := External.session p names method cfg policy admit bond) (w := w) sel at_ req
  exact ⟨(actual _ _ _ asked got).1,model req sel at_ got⟩

end ViveProofs.Concurrency.Blocking
