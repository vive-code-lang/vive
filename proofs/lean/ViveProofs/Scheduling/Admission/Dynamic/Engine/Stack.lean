-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.Engine
import Vive.Core.Reference.WorkerExecution

namespace ViveProofs.Scheduling.Admission.Dynamic.Engine
open Vive.Core Reference

open Machine (Frame Continuation Next)
open Provider.Replay (Request request?)
open ParallelReturn (withCaller resumeCaller advance_with_caller)
open ViveProofs.Concurrency.Serial (Known)
variable {e : Engine σ} {p : Checked} {pol : RunPolicy} {f : Frame}

theorem step.unique (a : e.step p pol f ks m x out y) (h : e.step p pol f ks m x next z) : out = next ∧ y = z := by
  unfold Engine.step at a h
  cases s : e.ask p f <;> rw [s] at a h
  · exact ⟨Except.ok.inj (a.1.symm.trans h.1),a.2.trans h.2.symm⟩
  rename_i pair
  cases pair
  exact Prod.mk.inj (Except.ok.inj (a.symm.trans h))

private theorem extend (q : Request p f) (poll : Poller σ) :
    query q poll (ks ++ saved :: tail) m x = (query q poll ks m x).map (fun r => (withCaller saved tail r.1,r.2)) := by
  unfold query
  cases poll q.leaf q.values m x
  · rfl
  rename_i pair
  obtain ⟨v,y⟩ := pair
  cases v <;> rfl

theorem step.under (a : e.step p pol f ks m x out y) (saved : Continuation) (tail : List Continuation) :
    e.step p pol f (ks ++ saved :: tail) m x (withCaller saved tail out) y := by
  unfold Engine.step at a ⊢
  cases s : e.ask p f <;> rw [s] at a
  · exact ⟨by rw [advance_with_caller,a.1]; rfl,a.2⟩
  rename_i pair
  obtain ⟨q,poll⟩ := pair
  change query q poll ks m x = .ok _ at a
  change query q poll (ks ++ saved :: tail) m x = .ok _
  rw [extend,a]; rfl

theorem inner (a : e.step p pol f (ks ++ saved :: tail) m x out y) :
    ∃ v, e.step p pol f ks m x v y ∧ withCaller saved tail v = out := by
  unfold Engine.step at a ⊢
  cases s : e.ask p f <;> rw [s] at a
  · obtain ⟨edge,keep⟩ := a
    rw [advance_with_caller] at edge
    cases h : Machine.advance p (e.choose pol f x) f ks m <;> rw [h] at edge
    · contradiction
    exact ⟨_,⟨rfl,keep⟩,Except.ok.inj edge⟩
  rename_i pair
  obtain ⟨q,poll⟩ := pair
  change query q poll (ks ++ saved :: tail) m x = .ok _ at a
  rw [extend] at a
  cases h : query q poll ks m x <;> rw [h] at a
  · contradiction
  rename_i pair
  obtain ⟨v,z⟩ := pair
  obtain ⟨eq,rfl⟩ := Prod.mk.inj (Except.ok.inj a)
  exact ⟨v,h,eq⟩

end ViveProofs.Scheduling.Admission.Dynamic.Engine
