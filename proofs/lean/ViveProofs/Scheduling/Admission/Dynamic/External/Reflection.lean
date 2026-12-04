-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Step

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Stop Next)
open ViveProofs.Concurrency.Serial (Known)

variable {p : Checked} {pol : RunPolicy} {f : Frame} {driver : Provider.Oracle σ}

private theorem replace {x : Cursor σ} (on : request f)
    (called : Provider.Call (Virtual.graph p) (supply p pol driver)
      ((Virtual.map p).frame f) ((Virtual.map p).stack ks) m x out y) :
    ∃ v, Step p pol driver f ks m x v y ∧ (Virtual.map p).next v = out := by
  obtain ⟨yes,no,site,flag⟩ := gate on
  cases called with
  | dispatch pc args found leaf reply =>
    change (Virtual.worker p f.proc).code[f.pc]? = _ at pc
    rw [Virtual.worker,Virtual.copied,site,flag] at pc
    cases pc
    rw [Virtual.active] at found
    cases Except.ok.inj found
    cases Option.some.inj leaf
    cases args
    obtain ⟨rfl,rfl⟩ := own.mp reply
    exact ⟨_,⟨.ordinary (Virtual.chose on site),by simp [Bits.next,on]⟩,rfl⟩

private theorem resume (mem : f.proc ∈ p.procs) (off : request f = false)
    (called : Provider.Call (Virtual.graph p) (supply p pol driver)
      ((Virtual.map p).frame f) ((Virtual.map p).stack ks) m x out y) :
    ∃ v, Step p pol driver f ks m x v y ∧ (Virtual.map p).next v = out := by
  cases called with
  | @dispatch name _ _ _ _ _ _ _ _ _ _ _ site args found leaf reply =>
    change (Virtual.worker p f.proc).code[f.pc]? = _ at site
    rw [Virtual.unchanged off] at site
    rw [Virtual.resolve (Virtual.reserved mem site)] at found
    cases h : Machine.findProc p name <;> simp only [h,Except.map] at found
    · contradiction
    cases Except.ok.inj found
    obtain ⟨response,bits⟩ := (picked h leaf).mp reply
    exact ⟨_,⟨.foreign (.dispatch site args h leaf response),by simpa [Bits.next,off] using bits⟩,rfl⟩

theorem reflected (mem : f.proc ∈ p.procs) (step : Issued p pol driver f ks m x out y) :
    ∃ v, Step p pol driver f ks m x v y ∧ (Virtual.map p).next v = out := by
  cases step with
  | foreign asked =>
    cases on : request f
    · exact resume mem on asked
    · exact replace on asked
  | ordinary ran =>
    cases on : request f
    · rw [Virtual.advance mem on] at ran
      cases go : Machine.advance p pol f ks m <;> rw [go] at ran
      · contradiction
      exact ⟨_,⟨.ordinary (by simpa [mode,on] using go),by simp [Bits.next,on]⟩,Except.ok.inj ran⟩
    · obtain ⟨_,_,site,flag⟩ := gate on
      have reply := Virtual.received (env := supply p pol driver) (x := x) (ks := ks) (m := m)
        (p := p) site flag (own.mpr ⟨rfl,rfl⟩)
      exact (reply.no_ordinary _ _ ran).elim

end ViveProofs.Scheduling.Admission.Dynamic.External
