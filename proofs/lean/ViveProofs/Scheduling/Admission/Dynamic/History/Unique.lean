-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Scheduling.Admission.Dynamic.History.Transfer

namespace ViveProofs.Scheduling.Admission.Dynamic.History
open Vive.Core Reference

open Vive.Compiler.Correspondence.Lexical
open SmallStep (Activation Code Dispatch Tick Path Finite start dispatch)
open Borrowed (Actuals)

variable {src : Borrowed.Program} {pol : RunPolicy}

theorem functional (f : Offer σ) : SmallStep.Functional (send src pol f) where
  same := by
    intro site req args before one x two y a b
    cases req
    case launch =>
      obtain ⟨l,p,m,rfl⟩ := a
      obtain ⟨r,q,n,rfl⟩ := b
      obtain ⟨rfl,eq⟩ := Prod.mk.inj (Option.some.inj (p.symm.trans q))
      exact ⟨rfl,Prod.ext (m.trans n.symm) eq⟩
    all_goals
      obtain ⟨c,m⟩ := (SmallStep.functional (p := src)).same a.1 b.1
      exact ⟨c,Prod.ext m (a.2.trans b.2.symm)⟩

private theorem same {f : Dispatch ι ω} (det : SmallStep.Functional f) {c : Code ι α}
    (one : Path f c m k z) : ∀ {v w s}, k = .done v → Finite f c m w s → v = w ∧ z = s := by
  induction one with
  | refl =>
    rintro v w s rfl other
    cases other with
    | refl => exact ⟨rfl,rfl⟩
    | cons step _ => cases step
  | cons step _ ih =>
    intro _ _ _ ret other
    cases other with
    | refl => cases step
    | cons first rest =>
      obtain ⟨rfl,rfl⟩ := Tick.unique det step first
      exact ih ret rest

theorem Runs.unique (h : Runs src pol f name xs a v z) (k : Runs src pol f name xs a w t) : v = w ∧ z = t :=
  same (functional f) h rfl k

private def save : Offer (List Bool × Record) := fun g n state =>
  (sequence state.1).map fun (bit,tail) => (bit,tail,state.2 ++ [⟨g,n,bit⟩])

private theorem save_log (log start_ : Record) : Reads save (votes log,start_) log ([],start_ ++ log) := by
  induction log generalizing start_ with
  | nil => simp [Reads,votes]
  | cons x xs ih =>
    refine ⟨(votes xs,start_ ++ [x]),rfl,?_⟩
    simpa using ih (start_ ++ [x])

/-- At fixed inputs the chronological proposed votes determine
    the lexical observation names, result and final memory. -/
theorem Issued.unique (left : Issued src name pol xs m log v n) (right : Issued src name pol xs m other w s)
    (bits : votes log = votes other) : log = other ∧ v = w ∧ n = s := by
  have first : Runs src pol save name xs (m,votes log,[]) v (n,[],log) := runs_iff.mpr ⟨log,save_log log [],left⟩
  have last : Runs src pol save name xs (m,votes other,[]) w (s,[],other) := runs_iff.mpr ⟨other,save_log other [],right⟩
  rw [bits] at first
  obtain ⟨out,eq⟩ := first.unique last
  exact ⟨(Prod.mk.inj (Prod.mk.inj eq).2).2,out,(Prod.mk.inj eq).1⟩

end ViveProofs.Scheduling.Admission.Dynamic.History
