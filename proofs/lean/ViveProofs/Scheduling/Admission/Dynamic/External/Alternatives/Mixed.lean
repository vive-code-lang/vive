-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Label
import ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives.Replay

namespace ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
open Vive.Core Reference

open Scheduler (Task Activation World)
open Vive.Runtime.Service (RunOptions)
open Interleaving
open ViveProofs.Concurrency
open ViveProofs.Concurrency.Confluence (job Thread Job)
open ViveProofs.Concurrency.Interference (Move Clean Crosses Commute Flexible Independent Chain Normal)
open Vive.Compiler.Correspondence.Scheduling (phase)
open Vive.Compiler.Correspondence.Lexical.Borrowed (Actuals aligned)
variable {p : Checked} {cfg : RunOptions} {pol : RunPolicy} {α σ : Type}

variable {F : Family α} {a c : Thread} {poll : Poller Unit}
open Ballots (operation fixed)

private def Ordinary (p : Checked) (a : Thread) := request a.frame = false ∧ Provider.Replay.request? p a.frame = none

private theorem ordinary (h : Ordinary p a) :
    operation p cfg pol poll b a (m,()) = .ok (u,n,()) ↔ Interference.advance p cfg pol a m = .ok (u,n) := by
  unfold operation Engine.action
  simp only [Engine.ask,Ballots.voting,h.2]
  change (Interference.advance p cfg (mode pol a.frame (fixed b)) a m).map _ = .ok (u,n,()) ↔ _
  simp only [mode,h.1,Bool.false_eq_true,↓reduceIte]
  cases Interference.advance p cfg pol a m <;> simp [Except.map,Prod.ext_iff]

private theorem own (port : Portable poll) (special : ¬Ordinary p a) (go : operation p cfg pol poll b a (m,()) = .ok (u,n,())) :
    n = m ∧ ∀ z, operation p cfg pol poll b a (z,()) = .ok (u,z,()) := by
  cases key : Provider.Replay.request? p a.frame with
  | none =>
    cases ask_ : request a.frame
    · exact (special ⟨ask_,key⟩).elim
    obtain ⟨eq,move⟩ := Ballots.charged ask_ go
    exact ⟨(Prod.mk.inj eq).1,fun z => move (z,())⟩
  | some q =>
    have ran : (engine poll).action p cfg pol a (m,fixed b,()) = .ok (u,n,fixed b,()) := Ballots.action_iff.mpr go
    obtain ⟨eq,_,move⟩ := port.moves q ran
    exact ⟨eq,fun z => Ballots.action_iff.mp (move z (fixed b))⟩

/-- Each discretionary launch and native response carries
    its own choice. The local action consults its operand
    packet and passes the shared program memory through. -/
theorem crossed (port : Recordable F) (h : Commute (Interference.advance p cfg pol) a c m) (i j : Bool × α) :
    Crosses (actions p cfg pol F i) (actions p cfg pol F j) a c (m,()) := by
  rintro u v ⟨n,⟨⟩⟩ ⟨z,⟨⟩⟩ left right
  by_cases one : Ordinary p a
  · by_cases two : Ordinary p c
    · obtain ⟨w,first_,last⟩ := h ((ordinary one).mp left) ((ordinary two).mp right)
      exact ⟨(w,()),(ordinary two).mpr first_,(ordinary one).mpr last⟩
    · obtain ⟨rfl,move⟩ := own (port j.2) two right
      exact ⟨(n,()),move n,left⟩
  · obtain ⟨rfl,move⟩ := own (port i.2) one left
    exact ⟨(z,()),right,move z⟩

theorem flexible (port : Recordable F) (ok : Independent (Interference.advance p cfg pol) m t) :
    Flexible (actions p cfg pol F) (m,()) t :=
  ok.widen fun _ _ => crossed port

end ViveProofs.Scheduling.Admission.Dynamic.External.Alternatives
