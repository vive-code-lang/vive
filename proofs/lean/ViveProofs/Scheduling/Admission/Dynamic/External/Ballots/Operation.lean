-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Session
import ViveProofs.Concurrency.Interference.Choices

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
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
open Interference (Action Crosses Commute Flexible Independent Chain Normal)
open Confluence (Thread Job)
variable {poll : Poller σ} {e : Session σ}

/-- One choice attached to the current actor, with the rest
    of the stream left to subsequent actors. -/
def voting (poll : Poller σ) (b : Bool) : Engine σ := ⟨fun _ _ => b,id,some poll⟩

abbrev operation (p : Checked) (cfg : RunOptions) (pol : RunPolicy) (poll : Poller σ) (b : Bool) :=
  (voting poll b).action p cfg pol

abbrev family (e : Session σ) := operation (σ := σ) e.graph e.cfg e.policy

abbrev fixed (b : Bool) : Bits := fun _ => b
@[simp] theorem fixed_next : (fixed b).next ask = fixed b := by cases ask <;> rfl

def attach (b : Bool) (x : Memory × σ) : Store σ := (x.1,fixed b,x.2)
def detach (x : Store σ) : Memory × σ := (x.1,x.2.2)

private theorem injected {x y : Memory × σ} (h : attach b x = attach b y) : x = y := congrArg detach h

def mark (b : Bool) (v : Job × Memory × σ) := (v.1,attach b v.2)

variable {m n : Memory × σ} {t u : Job}
theorem action_eq (a : Thread) (x : Memory × σ) :
    (engine poll).action p cfg policy a (attach b x) = ((operation p cfg policy poll b) a x).map (mark b) := by
  unfold operation Engine.action
  simp only [Engine.ask,engine,voting]
  cases ask_ : Provider.Replay.request? p a.frame with
  | none =>
    change (Interference.advance p cfg (mode policy a.frame (fixed b)) a x.1).map _ =
      ((Interference.advance p cfg (mode policy a.frame (fixed b)) a x.1).map _).map _
    cases Interference.advance p cfg (mode policy a.frame (fixed b)) a x.1 <;> cases on : request a.frame <;>
      simp [Except.map,Engine.after,on,attach,mark] <;> rfl
  | some q =>
    change (Engine.query q (supplied poll) a.stack x.1 (fixed b,x.2)).map _ =
      ((Engine.query q poll a.stack x.1 x.2).map _).map _
    unfold Engine.query supplied
    cases poll q.leaf q.values x.1 x.2 <;> rfl

theorem action_iff {a : Thread} :
    (engine poll).action p cfg policy a (attach b m) = .ok (u,attach b n) ↔ operation p cfg policy poll b a m = .ok (u,n) := by
  rw [action_eq]
  cases operation p cfg policy poll b a m with
  | error => simp [Except.map]
  | ok v =>
    obtain ⟨k,x⟩ := v
    simp only [Except.map,Except.ok.injEq,mark,Prod.mk.injEq]
    exact and_congr_right fun _ => ⟨injected,congrArg _⟩

theorem move_iff :
    Move (act e poll) i t (attach b m) u (attach b n) ↔ Move (family e poll b) i t m u n :=
  ⟨fun go => go.translate (fun _ _ => action_iff.mp) injected,fun go => go.translate (fun _ _ => action_iff.mpr) (congrArg _)⟩

theorem erase (h : Commute ((engine poll).action p cfg policy) a c (attach b m)) :
    Commute (operation p cfg policy poll b) a c m := by
  intro u v n z l r
  obtain ⟨w,one,two⟩ := h (action_iff.mpr l) (action_iff.mpr r)
  rw [action_eq] at one
  cases eq : operation p cfg policy poll b c n <;> rw [eq] at one
  · contradiction
  rename_i pair
  obtain ⟨v',x⟩ := pair
  cases one
  exact ⟨x,rfl,action_iff.mp two⟩

end ViveProofs.Scheduling.Admission.Dynamic.External.Ballots
