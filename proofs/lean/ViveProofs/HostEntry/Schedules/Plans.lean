-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.HostEntry.Schedules.Interpreter
import ViveProofs.HostEntry.Confluence

/-! Derive the common public contract using static independence of
    workers or a policy decision tree for a nullary entry. -/
namespace ViveProofs.HostEntry.Schedules
open Vive.Core Reference
open Concurrency.Interference (Source)
open Confluence (Selection Workers)

private theorem ready (c : Workers src p name) (valid : c.input args m) :
    ∃ t w, (Source.entry p {} policy c.proc args m).run ts = .ok (t,w) := by
  cases c with
  | ordinary plan => exact (plan.connection (cfg := {}) (policy := policy) valid).ready.stock ts
  | full plan _ => exact (plan.connect (cfg := {}) (policy := policy) valid).ready.stock ts

theorem statically (s : Selection p name) (made : prepareHostEntry p name = .ok e) (forms : HostProducts p.records) :
    Agreement p name xs policy := by
  apply Agreement.inputs made
  intro args m given
  have prep := Prepared.checked made
  obtain ⟨g,lower,hg⟩ := prep.specialized
  cases Except.ok.inj (lower.symm.trans s.chosen)
  have graph : e.program = s.lowered.declineAssembly := hg.symm
  have hit := prep.resolved
  rw [graph] at hit
  have proc : e.proc = s.workers.proc := Option.some.inj (hit.symm.trans s.workers.resolved)
  let c := Source.entry s.lowered.declineAssembly {} policy s.workers.proc args m
  have prog : process e policy args m = c := by rw [process,graph,proc]
  have supplied := (bound made).mp given
  rw [graph,proc] at prep supplied
  obtain ⟨_,typed⟩ := s.typed
  have input := Workers.accepted (c := s.workers) supplied typed (forms.lowered s.chosen)
  constructor
  · rintro ts ⟨r,b⟩ h
    obtain ⟨_,_,_,_,take,view⟩ := seen made given h
    have report := (reported made).mp view
    rw [graph,proc] at report
    rw [prog] at take
    obtain ⟨fuel,_,out⟩ := s.realizes forms prep supplied take report
    exact ⟨fuel,out⟩
  · rintro fuel ⟨r,b⟩ h
    obtain ⟨args',m',stop,z,start,out,_,all⟩ := s.observed forms h
    have initial : e.bind xs = .ok (args',m') := (bound made).mpr (by rwa [graph,proc])
    cases Except.ok.inj (given.symm.trans initial)
    let cost := c.time (List.range fuel)
    refine ⟨cost,fun ticks => ?_⟩
    by_cases enough : cost ≤ ticks.length
    · obtain ⟨_,_,_,entry,rfl⟩ := (all ticks).2 enough
      exact .inl (done made given (prog.symm ▸ (show c.run ticks = _ from entry)) ((reported made).mpr (by rwa [graph,proc])))
    · obtain ⟨task,w,stage⟩ := ready (policy := policy) (ts := ticks) s.workers input
      refine .inr ⟨by omega,live made given (prog.symm ▸ (show c.run ticks = _ from stage)) ?_⟩
      intro s hs bs last
      subst task
      exact enough ((all ticks).1 stage)

theorem decided (c : Decisions.Certificate p name [] b) : Agreement p name xs policy := by
  apply Agreement.inputs c.prepared
  intro args m given
  obtain ⟨_,empty,_⟩ := (bound c.prepared).mp c.initial
  obtain ⟨_,supplied,_⟩ := (bound c.prepared).mp given
  have eq : xs = [] := List.eq_nil_of_length_eq_zero (supplied.arity.trans empty.arity.symm)
  subst xs
  constructor
  · intro ts obs h
    obtain ⟨_,_,_,_,ran,report⟩ := seen c.prepared c.initial h
    cases Except.ok.inj (report.symm.trans (c.scheduled ran))
    exact ⟨_,c.public policy (Nat.le_refl _)⟩
  · intro _ obs h
    rw [c.observed h]
    refine ⟨b.workers,fun ticks => ?_⟩
    obtain ⟨t,w,ran,test⟩ := (c.answers.property policy).2 ticks
    cases t with
    | returned => exact .inl (done c.prepared c.initial ran test)
    | active | joining => exact .inr ⟨test,live c.prepared c.initial ran (by simp)⟩

end ViveProofs.HostEntry.Schedules
