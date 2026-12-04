-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.External.Poll
import ViveProofs.Scheduling.Admission.Dynamic.External.Step

namespace ViveProofs.Scheduling.Admission.Dynamic.External
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider.Replay (Request request?)

variable {f : Frame} {p : Checked} {pol : RunPolicy} {poll : Poller σ} {x y : Cursor σ} {driver : Provider.Oracle σ}

def immediateStep (pol : RunPolicy) (p : Checked) (f : Frame) (ks : List Continuation)
    (m : Memory) (x : Cursor σ) (out : Next) (y : Cursor σ) :=
  Machine.advance p (mode pol f x.1) f ks m = .ok out ∧ y = (x.1.next (request f),x.2)

theorem pass (h : immediateStep pol p f ks m x out y) : Step p pol driver f ks m x out y := by
  obtain ⟨go,rfl⟩ := h
  exact ⟨.ordinary go,rfl⟩

theorem local_ (no : request? p f = none) (h : Step p pol driver f ks m x out y) : immediateStep pol p f ks m x out y := by
  cases x; cases y
  cases h.1 with
  | ordinary go => exact ⟨go,Prod.ext h.2 rfl⟩
  | foreign asking =>
    cases asking with
    | dispatch site prep sel leaf _ =>
      let req := Request.mk _ _ _ _ _ _ _ _ _ _ site prep sel leaf
      rw [req.selected] at no
      cases no

theorem away (no : request? p f = none) : Attempt p pol poll f ks m x out y ↔ Step p pol driver f ks m x out y := by
  have asked : (engine poll).ask p f = none := by simp [Engine.ask,no]
  change (engine poll).step p pol f ks m x out y ↔ _
  rw [Engine.step,asked]
  change Machine.advance p (mode pol f x.1) f ks m = .ok out ∧ y = _ ↔ _
  rw [after]
  exact ⟨pass,local_ no⟩

theorem answer_iff (q : Request p f) :
    Step p pol driver f ks m x out y ↔ ∃ val, driver q.leaf q.values m x.2 val y.2 ∧
      y.1 = x.1 ∧ out = .next (q.continue_ val) ks val.mem := by
  have off := ordinary q.site
  constructor
  · cases x; cases y
    rintro ⟨step,keep⟩
    simp only [Bits.next,off,Bool.false_eq_true,↓reduceIte] at keep
    cases step with
    | ordinary run =>
      obtain ⟨_,no⟩ := q.pending
      rw [run] at no
      cases no
    | foreign called =>
      cases called with
      | dispatch site prep sel leaf sent =>
        let req := Request.mk _ _ _ _ _ _ _ _ _ _ site prep sel leaf
        have eq := Option.some.inj (req.selected.symm.trans q.selected)
        rw [←eq]
        exact ⟨_,sent,keep,rfl⟩
  · rintro ⟨val,sent,bits,rfl⟩
    exact ⟨.foreign (.dispatch q.site q.prepared q.found q.native sent),by simpa [Bits.next,off] using bits⟩

theorem send_iff : supplied poll leaf args m x = .ok (value,y) ↔ poll leaf args m x.2 = .ok (value,y.2) ∧ y.1 = x.1 := by
  obtain ⟨b,t⟩ := y
  unfold supplied
  cases poll leaf args m x.2 with
  | error => simp [Except.map]
  | ok a => obtain ⟨_,_⟩ := a; simp [Except.map,eq_comm,and_left_comm,and_comm,and_assoc]

theorem attempts (q : Request p f) :
    Attempt p pol poll f ks m x out y ↔ ∃ val, poll q.leaf q.values m x.2 = .ok (val,y.2) ∧
      y.1 = x.1 ∧ out = Engine.answer q ks m val := by
  change (engine poll).step p pol f ks m x out y ↔ _
  rw [Engine.received q (send := supplied poll) rfl]
  simp only [send_iff,and_assoc]

end ViveProofs.Scheduling.Admission.Dynamic.External
