-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Bits
import Vive.Compiler.Correspondence.Tasks.History.Record

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving

variable {p : Checked} {cfg : RunOptions} {policy : RunPolicy} {d : Hosted.Driver σ}
open Vive.Compiler.Correspondence.Scheduling (driven turn)
open Vive.Compiler.Correspondence.Tasks.History (Recorded Stamp stamp at_leaf child)


/-- One physical admission with both ends of its actual worker
    visit and the vote consulted at its scheduler timestamp. -/
structure OfferAt where
  tick : Nat
  mark : Stamp
  bit : Bool

def actor : Task → Option Activation
  | .active a => some a
  | _ => none

theorem picked {f : Activation → σ → Result (Task × σ)} (h : Scheduler.visit f i x t = .ok (u,y)) :
    actor (stamp path i t u m n).before = pick i t := by
  induction t generalizing i path u with
  | active => cases u <;> rfl
  | returned => cases u <;> rfl
  | joining a site cut l r il ir =>
    cases sel : turn i l r with
    | child side =>
      cases side
      · obtain ⟨_,one,rfl⟩ := child (b := ⟨a,site,cut,.left,r⟩) sel h
        simp only [Vive.Compiler.Correspondence.Scheduling.Branch.place,stamp,sel,pick]
        exact il one
      · obtain ⟨_,one,rfl⟩ := child (b := ⟨a,site,cut,.right,l⟩) sel h
        simp only [Vive.Compiler.Correspondence.Scheduling.Branch.place,stamp,sel,pick]
        exact ir one
    | collect | propagate => cases u <;> simp [stamp,pick,actor,sel]

def offer (i : Nat) (mark : Stamp) (vote : Activation → Bool) : List OfferAt :=
  match actor mark.before with
  | some a => if request a.frame then [⟨i,mark,vote a⟩] else []
  | none => []

def events (vote : Nat → Activation → Bool) (ticks : List Nat) (log : List Stamp) :=
  (ticks.zip log).flatMap fun (i,s) => offer i s (vote i)

def proposals (vote : Nat → Activation → Bool) (ticks : List Nat) (log : List Stamp) := (events vote ticks log).map OfferAt.bit

@[simp] theorem events_cons : events f (i::ts) (x::xs) = offer i x (f i) ++ events f ts xs := rfl
@[simp] theorem proposals_cons : proposals f (i::ts) (x::xs) = (offer i x (f i)).map OfferAt.bit ++ proposals f ts xs := by
  simp [proposals]

theorem offered {g : Activation → σ → Result (Task × σ)} (h : Scheduler.visit g i x t = .ok (u,y)) :
    pack ((offer i (stamp path i t u m n) f).map OfferAt.bit) rest = record i t f rest := by
  unfold offer record asked
  rw [picked h]
  cases pick i t with
  | none => rfl
  | some a =>
    simp only [Option.any_some,Function.comp_apply]
    cases request a.frame <;> rfl

abbrev RecordedAt (driver : Hosted.Driver σ) (p : Checked) (cfg : RunOptions) (pol : RunPolicy) (f : Nat → Activation → Bool) :=
  Recorded (driven driver p cfg pol f) Prod.fst

/-- Any suffix can follow the votes made in a recorded run.
    Every proposal before that suffix comes directly from a
    physical conditional gate. -/
theorem recorded_script (h : RecordedAt d p cfg policy f t x ticks log u y) (rest : Bits) :
    Script d p cfg policy t x (pack (proposals f ticks log) rest) ticks u y rest := by
  induction h with
  | nil => exact .nil
  | cons step _ ih =>
    rw [proposals_cons,pack_append,offered step]
    exact .cons (recorded.trans step) (by rw [consumed]; exact ih)

theorem recorded_run (h : RecordedAt d p cfg policy f t x ticks log u y) :
    Hosted.run d p cfg policy t x ticks f = .ok (u,y) := by
  induction h with
  | nil => rfl
  | @cons i _ _ _ _ _ _ _ _ step _ ih =>
    change Hosted.step d p cfg policy i _ _ (f i) = _ at step
    rw [Hosted.run,step]
    exact ih

end ViveProofs.Scheduling.Admission.Dynamic.History
