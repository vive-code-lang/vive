-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Correspondence.Tasks.History.Turns

namespace Vive.Compiler.Correspondence.Tasks.History
open Core Reference

open Scheduler (Task Activation World)
open Scheduling (Side)

structure Returned where
  ok : Bool
  slots : Slots
  held : Standard.Local
  banks : Array System.Row

abbrev Returned.task (r : Returned) : Task := .returned (.returned r.ok r.slots) r.held r.banks

theorem Portion.finished (h : Portion p path (.returned stop grants banks) log result) :
    result = .returned stop grants banks := by
  induction log with
  | nil => cases h; rfl
  | cons _ _ ih =>
    cases h with | cons step next =>
    cases step with | direct run =>
    cases run
    exact ih next

inductive Weave : List Stamp → List Stamp → List Stamp → Prop where
  | nil : Weave [] [] []
  | left (h : Weave xs ys log) : Weave (s :: xs) ys (s :: log)
  | right (h : Weave xs ys log) : Weave xs (s :: ys) (s :: log)

theorem Weave.first (w : Weave xs ys log) : xs.Sublist log := by
  induction w with
  | nil => exact .slnil
  | left _ ih => exact .cons₂ _ ih
  | right _ ih => exact .cons _ ih

theorem Weave.second (w : Weave xs ys log) : ys.Sublist log := by
  induction w with
  | nil => exact .slnil
  | left _ ih => exact .cons _ ih
  | right _ ih => exact .cons₂ _ ih

def Returned.resume (a : Activation) (site : Parallel.Site) (left right : Returned) :=
  joined a site left.ok left.slots right.ok right.slots

def marker (path : List Side) (a : Activation) (site : Parallel.Site) (c : Standard.Cut) (l r : Returned)
    (held : Standard.Local) (bs : Array System.Row) (w : World) : Stamp :=
  ⟨path,.joining a site c l.task r.task,.active (Returned.resume a site l r held bs),w,w⟩

/-- The exact split of a successful join's visit history. The
    prefix is the weave of the two children. One stamp records
    the merge, followed by the parent's remaining visits. -/
inductive Collected (p : Checked) (path : List Side) (a : Activation) (site : Parallel.Site)
    (c : Standard.Cut) (done : Returned) : Task → Task → List Stamp → Prop where
  | both (l r : Returned) (weave : Weave xs ys initial)
      (first : Portion p (path ++ [.left]) left xs l.task)
      (second : Portion p (path ++ [.right]) right ys r.task)
      (ok : Scheduler.rejoin c l.held r.held = .ok held)
      (rest : Portion p path (.active (Returned.resume a site l r held bs)) tail done.task) :
      Collected p path a site c done left right (initial ++ marker path a site c l r held bs w :: tail)

theorem Portion.collect {done : Returned} (h : Portion p path (.joining a site c l r) log done.task) :
    Collected p path a site c done l r log := by
  induction log generalizing l r with
  | nil => cases h
  | cons head tail ih =>
    cases h with | cons step rest =>
    cases step with
    | direct op =>
      cases op with
      | merge ok => exact .both ⟨_,_,_,_⟩ ⟨_,_,_,_⟩ .nil .nil .nil ok rest
      | faultL | faultR => cases rest.finished
    | left sub =>
      cases ih rest with | both x y weave first second ok next =>
      exact .both x y (.left weave) (.cons sub first) second ok next
    | right sub =>
      cases ih rest with | both x y weave first second ok next =>
      exact .both x y (.right weave) first (.cons sub second) ok next

end Vive.Compiler.Correspondence.Tasks.History
