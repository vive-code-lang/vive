-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Diagnostics.SourceRows.Calls
import ViveProofs.Diagnostics.SourceRows.Operands

/-! Trace every initializer, projection, call and continuation to the matched source body. -/
namespace ViveProofs.Diagnostics.SourceRows
open Vive.Core Check

open Elaboration

theorem line (parent : Source d site) (prior : Ready d b)
    (ok : prepareLine p scope methods d visible names b pc site = .ok out) : Ready d out := by
  unfold prepareLine at ok
  obtain ⟨inv,_,ok⟩ := Result.bind_ok ok
  cases inv with
  | some v => exact call parent prior (by simpa only [bind_pure] using ok)
  | none =>
    simp only [pure_bind] at ok
    obtain ⟨state,run,ok⟩ := Result.bind_ok ok
    obtain ⟨lit,src⟩ := literals prior run
    obtain ⟨⟨places,ln⟩,resolve,done⟩ := Result.bind_ok ok
    obtain ⟨kept,updated⟩ := operation (parent.follows src) lit.1 resolve
    cases Except.ok.inj done
    exact (lit.places kept).entryLoans.addLine (parent.follows (src.trans updated))

private theorem prior (n : Nat) (bound : n ≤ d.body.size)
    (ok : Instructions.prior (Preparation.step p scope methods d names) d.body
      (Preparation.initial d) n = .ok (last,starts)) : Ready d last := by
  induction n generalizing last starts with
  | zero => cases ok; exact ⟨All.empty,All.empty,All.empty,.empty⟩
  | succ i ih =>
    rw [Instructions.prior_next] at ok
    obtain ⟨⟨b,xs⟩,ready,one⟩ := Result.bind_ok ok
    obtain ⟨buf,read,result⟩ := Result.bind_ok one
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Except.ok.inj result)
    have inside : i < d.body.size := bound
    have site : Source d d.body[i]! := by
      rw [getElem!_pos d.body i inside]
      exact .original (Array.getElem_mem inside)
    exact (line site (ih (by omega) ready) (ControlFlow.explained read)).schedule

private theorem lines (ok : prepareLines p scope methods d names = .ok (last,starts)) : Ready d last := by
  rw [Preparation.read_eq, Instructions.fold_eq] at ok
  exact prior _ (Nat.le_refl _) ok

private theorem checked (ok : prepare p scope methods d names = .ok built) :
    Carries d built.decl ∧ CallsOnly built.calls := by
  unfold prepare prepareWithLabels at ok
  split at ok
  · obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨⟨b,index⟩,mapped,ok⟩ := Result.bind_ok ok
    obtain ⟨_,found,literals_,table⟩ := lines mapped
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    obtain ⟨_,_,ok⟩ := Result.bind_ok ok
    cases Except.ok.inj ok
    exact ⟨⟨rfl,normalized _ (All.append.mpr ⟨literals_,found⟩)⟩,table⟩
  · cases Except.ok.inj ok; exact ⟨.refl d,.empty⟩

theorem prepared (ok : prepare p scope methods d names = .ok built) : Carries d built.decl := (checked ok).1

theorem invocation (ok : prepare p scope methods d names = .ok built) (hit : built.callAt pc = some (op,edges)) :
    IsCall op := by
  unfold Body.callAt at hit
  split at hit <;> try contradiction
  exact (checked ok).2 _ _ hit

end ViveProofs.Diagnostics.SourceRows
