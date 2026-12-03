-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Decisions
import ViveProofs.Concurrency.Interference.Sites

/-! # Observe a public invocation under an explicit worker schedule

    Preparation, input binding and terminal decoding are the public
    runner's own functions. A live prefix has no terminal report. -/
namespace ViveProofs.HostEntry.Schedules
open Vive.Core Reference
open Decisions (Observation)
open Concurrency.Interference (Source)

abbrev Entry := Vive.Core.HostEntry

def process (e : Entry) (policy : RunPolicy) (args : Slots) (m : Memory) := Source.entry e.program {} policy e.proc args m

private def decode (e : Entry) : Scheduler.Task × Scheduler.World → Result (Option Observation)
  | (.returned s ..,w) => (e.report s w.memory).map some
  | _ => .ok none

def run (p : Checked) (name : String) (xs : List HostInput) (policy : RunPolicy) (ticks : List Nat) : Result (Option Observation) := do
  let e ← prepareHostEntry p name
  let (args,m) ← e.bind xs
  decode e (← (process e policy args m).run ticks)

variable (made : prepareHostEntry p name = .ok e) (init : e.bind xs = .ok (args,m))
include made init

theorem done (h : (process e policy args m).run ticks = .ok (.returned s hs bs,w))
    (view : e.report s w.memory = .ok x) : run p name xs policy ticks = .ok (some x) := by
  simp [run,made,init,h,decode,view,bind,Except.bind,Except.map]

theorem live (h : (process e policy args m).run ticks = .ok (t,w))
    (still : ∀ {s hs bs}, t ≠ .returned s hs bs) : run p name xs policy ticks = .ok none := by
  simp only [run,made,init,h,bind,Except.bind]
  cases t <;> first | rfl | exact (still rfl).elim

theorem seen (h : run p name xs policy ticks = .ok (some x)) :
    ∃ s hs bs w, (process e policy args m).run ticks = .ok (.returned s hs bs,w) ∧ e.report s w.memory = .ok x := by
  simp only [run,made,init,bind,Except.bind] at h
  obtain ⟨⟨t,w⟩,step,view⟩ := Result.bind_ok h
  cases t with
  | active | joining => cases view
  | returned s hs bs =>
    cases out : e.report s w.memory <;> simp [decode,out,Except.map] at view
    exact ⟨s,hs,bs,w,step,by rw [out,view]⟩

omit made init

/-- A scheduled and a stock invocation admit exactly the same public
    results. One completion supplies a finite bound for every order. -/
structure Agreement (p : Checked) (name : String) (xs : List HostInput) (policy : RunPolicy) : Prop where
  realizes : ∀ {ts x}, run p name xs policy ts = .ok (some x) → ∃ fuel, runHostObserved p name xs fuel policy = .ok x
  converges : ∀ {fuel x}, runHostObserved p name xs fuel policy = .ok x →
    ∃ k, ∀ ts, run p name xs policy ts = .ok (some x) ∨ (ts.length < k ∧ run p name xs policy ts = .ok none)

theorem Agreement.equivalent (c : Agreement p name xs policy) :
    (∃ fuel, runHostObserved p name xs fuel policy = .ok x) ↔ ∃ ts, run p name xs policy ts = .ok (some x) := by
  constructor
  · rintro ⟨_,out⟩
    obtain ⟨k,all⟩ := c.converges out
    exact ⟨List.range k,(all _).resolve_right (by simp)⟩
  · rintro ⟨_,out⟩
    exact c.realizes out

theorem Agreement.unique (c : Agreement p name xs policy)
    (left : run p name xs policy ts = .ok (some x)) (right : run p name xs policy us = .ok (some y)) : x = y := by
  obtain ⟨_,first⟩ := c.realizes left
  obtain ⟨_,all⟩ := c.converges first
  simpa [right,eq_comm] using all us

theorem Agreement.inputs {e : Entry} (made : prepareHostEntry p name = .ok e)
    (ok : ∀ args mem, e.bind xs = .ok (args,mem) → Agreement p name xs policy) : Agreement p name xs policy := by
  cases h : e.bind xs with
  | ok pair => exact ok _ _ h
  | error =>
    constructor
    · simp [run,made,h,bind,Except.bind]
    · simp [runHostObserved,Vive.Core.HostEntry.runObserved,made,h,bind,Except.bind]

end ViveProofs.HostEntry.Schedules
