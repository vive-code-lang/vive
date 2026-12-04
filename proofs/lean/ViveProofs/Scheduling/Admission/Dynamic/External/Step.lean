-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Signal

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Stop Next)
open ViveProofs.Concurrency.Serial (Known)

variable {p : Checked} {pol : RunPolicy} {f : Frame} {driver : Provider.Oracle σ}

/-- One serial instruction in the original graph. A prepared
    native call advances the supplier and a discretionary launch
    advances the cursor. Other instructions preserve both. -/
def Step (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) (f : Frame) (ks : List Continuation)
    (m : Memory) (x : Cursor σ) (out : Next) (y : Cursor σ) :=
  Provider.Step p (mode pol f x.1) driver f ks m x.2 out y.2 ∧ y.1 = x.1.next (request f)

theorem Step.known (h : Step p pol driver f ks m x (.next g stack s) y) (with_ : Known p f ks) : Known p g stack := by
  cases x; cases y
  cases h.1 with
  | ordinary go => exact with_.next go
  | foreign sent => cases sent; exact with_

abbrev Issued (p : Checked) (pol : RunPolicy) (driver : Provider.Oracle σ) (f : Frame) (ks : List Continuation) :=
  Provider.Step (Virtual.graph p) pol (supply p pol driver) ((Virtual.map p).frame f) ((Virtual.map p).stack ks)

theorem ordinary {pc : Nat} (loc : f.proc.code[f.pc]? = some (.step (.call name ts args ws) yes pc)) : request f = false := by
  simp [request,loc]

private theorem prepared (on : request f) {x : Cursor σ} :
    ∃ v, Step p pol driver f ks m x v (x.1.tail,x.2) ∧
      Issued p pol driver f ks m x ((Virtual.map p).next v) (x.1.tail,x.2) := by
  obtain ⟨_,_,site,flag⟩ := gate on
  exact ⟨_,⟨.ordinary (Virtual.chose on site),by simp [Bits.next,on]⟩,
    .foreign (Virtual.received site flag (own.mpr ⟨rfl,rfl⟩))⟩

theorem Step.offered (go : Step p pol driver f ks m x out y) (mem : f.proc ∈ p.procs) :
    Issued p pol driver f ks m x ((Virtual.map p).next out) y := by
  obtain ⟨b,h⟩ := x
  obtain ⟨r,k⟩ := y
  obtain ⟨run,rfl⟩ := go
  cases run with
  | foreign sent =>
    cases sent with
    | dispatch site prep found leaf reply =>
      have plain := ordinary site
      have pc := (Virtual.unchanged (p := p) plain).trans site
      exact .foreign (.dispatch pc prep (Virtual.resolves found) leaf
        ((picked found leaf).mpr ⟨reply,by simp [Bits.next,plain]⟩))
  | ordinary ran =>
    cases on : request f
    · simp only [Bits.next,Bool.false_eq_true,↓reduceIte]
      simp only [mode,on,Bool.false_eq_true,↓reduceIte] at ran
      exact .ordinary (by rw [Virtual.advance mem on,ran]; rfl)
    · obtain ⟨v,⟨move,_⟩,sent⟩ := prepared (p := p) (pol := pol) (driver := driver) (ks := ks) (m := m) (x := (b,h)) on
      cases move with
      | ordinary same => rw [Except.ok.inj (ran.symm.trans same)]; exact sent
      | foreign invalid => exact (invalid.no_ordinary _ _ ran).elim

end ViveProofs.Scheduling.Admission.Dynamic.External
