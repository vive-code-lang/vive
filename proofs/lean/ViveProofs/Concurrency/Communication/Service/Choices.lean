-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Concurrency.Communication.Service.Needs
import ViveProofs.Concurrency.Decisions.Visits
import ViveProofs.Concurrency.Communication.Priority

/-! Enumerate the productive worker transitions for each option
    represented by the current path. Every tick that advances a
    worker occurs in the enumeration. -/
namespace ViveProofs.Concurrency.Communication.Service
open Vive.Core Reference Interleaving
open Scheduler (Activation Task World)
open Vive.Runtime.Service (RunOptions)

open Interference (Source Chain)
open Interference.Full (Stock)

private instance : Inhabited RunOptions := ⟨{}⟩

abbrev Choice := Decisions.ChoiceFor Vive.Compiler.Service.Launch.Query.read (Result Stock)

private def worker (p : Checked) (admitted : Bool) (a : Activation) (w : World) : Choice :=
  ⟨question a w.memory,fun cfg => productive p cfg (policy cfg admitted) a w,fun h => agrees h⟩

def choices (p : Checked) (s : Stock) (admitted := true) := Decisions.visits (worker p admitted) s.2 s.1

structure Input (α : Type) where
  graph : Checked
  initial : Stock
  observe : Scheduler.Outcome → α
  admitted : Bool := true

def Input.source (x : Input α) (c : RunOptions) : Source := ⟨x.graph,c,policy c x.admitted,x.initial.1,x.initial.2⟩

private theorem covered {x : Input α} (step : Edge (x.source cfg) s u) : ∃ k ∈ choices x.graph s x.admitted, k.take cfg = .ok u := by
  obtain ⟨_,_,tick,ran⟩ := step
  obtain ⟨k,mem,same⟩ := Decisions.visits_cover (worker x.graph x.admitted) s.2 s.1 tick
  exact ⟨k,mem,(same cfg).symm.trans ran⟩

def final? (x : Input α) : Stock → Option α
  | (.returned s h b,z) => some (x.observe (Scheduler.report s h b z))
  | _ => none

def MatchesValue (x : Input α) (val : α) (s : Stock) (cfg : RunOptions) :=
  Safe (x.source cfg) → ∀ {n t r}, Chain (Edge (x.source cfg)) s n t → final? x t = some r → r = val

theorem finished (ok : final? x s = some val) : MatchesValue x val s cfg := by
  intro safe n t r path done
  cases path with
  | stop => exact Option.some.inj (done.symm.trans ok)
  | next step tail =>
    obtain ⟨t,w⟩ := s
    cases t <;> try contradiction
    exact (terminal step).elim

def Rest (x : Input α) (val : α) (k : Choice) (c : RunOptions) :=
  ∀ {u}, k.take c = .ok u → MatchesValue x val u c

theorem rest (start : final? x s = none) (next : ∀ k ∈ choices x.graph s x.admitted, Rest x val k cfg) :
    MatchesValue x val s cfg := by
  intro safe n t r path done
  cases path with
  | stop => cases done.symm.trans start
  | next step tail =>
    obtain ⟨k,mem,go⟩ := covered step
    exact next k mem go safe tail done

end ViveProofs.Concurrency.Communication.Service
