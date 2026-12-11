-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Choices
import ViveProofs.Concurrency.Communication.Protocol

/-! Check a frame-local candidate once and move it ahead of its
    siblings. The candidate is independent of both the store and
    launch options. Every completed schedule still has a matching
    completion after the preferred step. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Scheduler (visit)
open Interference (Source Chain Normal)
open Interference.Full (Stock Handler Included Free Reached isolated)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Service.Launch (Query)

private def quiet (p : Checked) (a : Activation) :=
  a.frame.proc.code[a.frame.pc]?.any (isolated p) && decide (question a {} = .fixed)

private theorem quiet.free {a : Activation} (ok : quiet p a) : Free (productive p cfg policy_) a := by
  have fit := (Bool.and_eq_true_iff.mp ok).1
  cases pc : a.frame.proc.code[a.frame.pc]? <;> simp only [pc,Option.any] at fit
  · contradiction
  · intro w u z ran other
    exact local_action pc fit ran other

private def actor (p : Checked) (admitted : Bool) (a : Activation) (w : World) :=
  if quiet p a then productive p {} (policy {} admitted) a w else .error "a shared operation"

private theorem actor.free (p : Checked) (admitted : Bool) (a : Activation) : Free (actor p admitted) a := by
  intro w u z ran s
  unfold actor at *
  split at ran
  · rename_i ok
    rw [if_pos ok]
    exact quiet.free ok ran s
  · contradiction

private theorem includes (p : Checked) (cfg : RunOptions) (admitted : Bool) : Included (actor p admitted) (productive p cfg (policy cfg admitted)) := by
  rintro a w ⟨t,z⟩ ran
  unfold actor at ran
  split at ran <;> try contradiction
  rename_i ok
  have none_ := of_decide_eq_true (Bool.and_eq_true_iff.mp ok).2
  cases ran.symm.trans (quiet.free ok ran w)
  let fresh : World := {w with memory := {}}
  have eq : (question a fresh.memory).read {} = (question a fresh.memory).read cfg := by
    simp only [fresh,none_,Query.read,Query.tests,List.map_nil]
  have move := quiet.free ok ran fresh
  rw [agrees eq] at move
  exact quiet.free ok move w

private def select (p : Checked) : Task → Option Nat
  | .active a => if quiet p a then some 0 else none
  | .returned .. => none
  | .joining _ _ _ l r =>
    if (l matches .returned ..) && (r matches .returned ..) then some 0
    else ((select p l).map (2*·)).orElse fun _ => (select p r).map (2*·+1)

def Preferred (p : Checked) (x y : Stock) (admitted := true) := ∃ i, visit (actor p admitted) i x.2 x.1 = .ok y

def prefer? (p : Checked) (s : Stock) (admitted := true) : Option {u // Preferred p s u admitted} := do
  let i ← select p s.1
  match ran : visit (actor p admitted) i s.2 s.1 with
  | .error _ => none
  | .ok t => some ⟨t,i,ran⟩

private theorem present {x : Input α} (path : Chain (Edge (x.source cfg)) s n t) (begin_ : final? x s = none) (done_ : final? x t = some r) :
    Reached (x.source cfg) s ∧ phase s.1 = .live := by
  cases path with
  | stop => cases begin_.symm.trans done_
  | next one _ => exact ⟨one.1,one.2.1⟩

private theorem settled {x : Input α} (done_ : final? x t = some r) : Normal (Prefer c f) t := by
  obtain ⟨task,w⟩ := t
  cases task with
  | active | joining => cases done_
  | returned s _ _ =>
    rintro _ ⟨_,live,_⟩
    cases s <;> contradiction

theorem preferred (start : final? x s = none) (step : Preferred x.graph s u x.admitted) (after : MatchesValue x val u cfg) :
    MatchesValue x val s cfg := by
  intro safe n t r path done_
  obtain ⟨seen,live⟩ := present path start done_
  have loc : Interference.Priority (Prefer (x.source cfg) (actor x.graph x.admitted)) (Edge (x.source cfg)) :=
    priority safe (includes x.graph cfg x.admitted) (actor.free x.graph x.admitted)
  obtain ⟨_,_,rest_⟩ := path.prefer loc (settled done_) ⟨seen,live,step⟩
  exact after safe rest_ done_

end ViveProofs.Concurrency.Communication.Service
