-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Status
import ViveProofs.Scheduling.Admission.Dynamic.External.Diagnostic

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Vive.Compiler.Correspondence
open Lexical (Packet resultWidth emitted HostFrame)
open Lexical.Borrowed (Actuals aligned returned)
open Interleaving
open Vive.Runtime.Service (RunOptions)
open Lexical.SmallStep (Current Visible dispatch Disabled Functional Path Tick Live Blocks Diverges Converges)
open Lexical.SmallStep.Intent (seeks)
variable {poll : Poller σ} {src : Lexical.Borrowed.Program} {pol : RunPolicy} {x : Store σ}

private abbrev mark (w : Watch σ) : Lexical.SmallStep.Watch Lexical.SmallStep.Activation (Store σ) := fun _ => w.intent

private theorem here (h : Lexical.SmallStep.Current (mark (delayed poll)) c x) :
    (∃ msg, Lexical.SmallStep.Current (mark (reporting poll msg)) c x) ∨ Lexical.SmallStep.Current (mark (waiting poll)) c x := by
  induction h with
  | @request _ req _ _ _ _ hit =>
    cases req <;> try contradiction
    rcases hit with ⟨msg,h⟩|spin
    · exact .inl ⟨msg,.request h⟩
    · exact .inr (.request spin)
  | enter _ ih =>
    rcases ih with ⟨msg,h⟩|spin
    · exact .inl ⟨msg,.enter h⟩
    · exact .inr (.enter spin)

theorem delayed_cases (hit : seeks (source src pol (settled poll)) (delayed poll).intent name xs x) :
    (∃ msg, Diagnostic src pol poll name xs x msg) ∨ seeks (source src pol (settled poll)) (waiting poll).intent name xs x := by
  obtain ⟨_,_,path,now⟩ := hit
  rcases here now with ⟨msg,bad⟩|spin
  · exact .inl ⟨msg,_,_,path,bad⟩
  · exact .inr ⟨_,_,path,spin⟩

private theorem spin_disabled {req : Lexical.Request} (spin : (waiting poll).intent req args x) :
    Disabled (Lexical.SmallStep.dispatch (source src pol (settled poll))) site req args x := by
  cases req <;> try contradiction
  rintro ⟨_,_,_,⟨⟨_,_,received,_⟩,_⟩,_⟩
  exact Settles.finite received spin

private theorem error_disabled {req : Lexical.Request} (bad : (reporting poll msg).intent req args x) :
    Disabled (Lexical.SmallStep.dispatch (source src pol (settled poll))) site req args x := by
  cases req <;> try contradiction
  rintro ⟨_,_,_,⟨⟨_,_,received,_⟩,_⟩,_⟩
  exact Settles.available received bad

theorem waiting_blocks (hit : seeks (source src pol (settled poll)) (waiting poll).intent name xs x) :
    Blocks (source src pol (settled poll)) name xs x := by
  obtain ⟨_,_,path,mark_⟩ := hit
  exact ⟨_,_,path,Lexical.SmallStep.Current.unavailable (fun r => spin_disabled r) mark_⟩

theorem Diagnostic.blocks (hit : Diagnostic src pol poll name xs x msg) : Blocks (source src pol (settled poll)) name xs x := by
  obtain ⟨_,_,path,mark_⟩ := hit
  exact ⟨_,_,path,Lexical.SmallStep.Current.unavailable (fun r => error_disabled r) mark_⟩

private theorem endpoint {step : Lexical.SmallStep.Dispatch ι ω} (fixed : Functional step)
    (left : Lexical.SmallStep.Path step a s b t) (right : Lexical.SmallStep.Path step a s c u)
    (stopL : ¬Live step b t) (stopR : ¬Live step c u) : b = c ∧ t = u := by
  induction left with
  | refl =>
    cases right with
    | refl => exact ⟨rfl,rfl⟩
    | cons one _ => exact (stopL (.inr ⟨_,_,one⟩)).elim
  | cons one _ ih =>
    cases right with
    | refl => exact (stopR (.inr ⟨_,_,one⟩)).elim
    | cons other rest =>
      obtain ⟨rfl,rfl⟩ := Lexical.SmallStep.Tick.unique fixed one other
      exact ih rest stopL

private theorem incompatible (spin : Lexical.SmallStep.Current (mark (waiting poll)) c x)
    (bad : Lexical.SmallStep.Current (mark (reporting poll msg)) c x) : False := by
  induction spin with
  | @request _ req _ _ _ _ hit =>
    cases bad with
    | request err =>
      cases req <;> try contradiction
      exact Reports.finite err hit
  | enter _ ih => cases bad with | enter err => exact ih err

theorem Infinite.diagnostic (inf : Infinite src pol poll name xs x) (err : Diagnostic src pol poll name xs x msg) : False := by
  rcases inf with inf|waiting_
  · exact ((Lexical.SmallStep.divergence_iff (exclusive poll)).mp inf).2 err.blocks
  obtain ⟨_,_,left,spin⟩ := waiting_
  obtain ⟨_,_,right,bad⟩ := err
  obtain ⟨rfl,rfl⟩ := endpoint (Lexical.SmallStep.fixed (exclusive poll)) left right
    (Lexical.SmallStep.Current.unavailable (fun h => spin_disabled h) spin)
    (Lexical.SmallStep.Current.unavailable (fun h => error_disabled h) bad)
  exact incompatible spin bad

theorem Infinite.unfinished (inf : Infinite src pol poll name xs x) : ¬Converges (source src pol (settled poll)) name xs x :=
  alternative.mpr (inf.imp_right waiting_blocks)

/-- For a source whose requests are recognized, nontermination
    has exactly two causes once supplier errors are ruled out:
    lexical divergence or one indefinitely waiting call. -/
theorem infinite_cases (c : Sequential src p name target nominal true) (ok : c.valid xs) (fit : aligned c.proc xs)
    (h : HostFrame.conforms p (immediate poll)) :
    Infinite src pol poll name xs x ↔ ¬Converges (source src pol (settled poll)) name xs x ∧ ¬∃ msg, Diagnostic src pol poll name xs x msg := by
  constructor
  · exact fun inf => ⟨inf.unfinished,fun ⟨_,bad⟩ => inf.diagnostic bad⟩
  · rintro ⟨no,good⟩
    rcases alternative.mp no with inf|blocked
    · exact .inl inf
    rw [withheld_iff c ok h fit,←pending_iff c ok fit (conforms_settled h)] at blocked
    exact .inr ((delayed_cases blocked).resolve_left good)

end ViveProofs.Scheduling.Admission.Dynamic.External
