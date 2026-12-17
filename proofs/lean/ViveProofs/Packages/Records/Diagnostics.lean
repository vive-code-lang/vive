-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CLayout.HostObjects
import Vive.Analysis.Postorder.Refusal
import ViveProofs.Cost.Worklist.Attempt

/-! On records with admitted parameter growth, a native scan finishes
    or refuses at the exact first unresolved type. Declaration ordering
    can subsequently refuse a cycle of inline types. -/
namespace ViveProofs.Packages.Records.Diagnostics
open Vive.Core Native
open Typing.Nominals (Admitted)
open Vive.Analysis.Postorder (ofRoots)
open Vive.Analysis.Reachable (Refusal reachableFromRoots)
open Native.Layout (Required Resolved)

private theorem attempt (nom : Admitted p.records) (roots : List Ty) :
    ∃ order w, Cost.Worklist.Attempt (typeDependencies p) roots [] order
      (reachableFromRoots roots (typeDependencies p)) w := by
  obtain ⟨allowed,seed,next⟩ := Native.Layout.bounded_types nom roots
  exact Cost.Worklist.finite_attempt allowed seed fun a seen _ ok _ m => next a seen _ ((Native.Layout.child ok).mp m)

def Missing (p : Checked) (roots : List Ty) (reason : String) :=
  ∃ tried t, Refusal (typeDependencies p) roots [] tried t reason

theorem inspected (nom : Admitted p.records) (roots : List Ty) :
    Resolved p roots ∨ ∃ reason, Missing p roots reason := by
  obtain ⟨tried,w,read⟩ := attempt nom roots
  have ev := read.evidence
  cases result : reachableFromRoots roots (typeDependencies p)
  · rw [result] at ev
    exact .inr ⟨_,tried,ev⟩
  · exact .inl (Vive.Analysis.Reachable.admits_iff_finite_solution.mp ⟨_,result⟩)

theorem terminates (nom : Admitted p.records) (roots : List Ty) :
    ∃ value, Vive.Analysis.Postorder.walk (typeDependencies p) roots [] {} {} #[] false = some value := by
  rcases inspected nom roots with ok | ⟨_,_,_,fail⟩
  · obtain ⟨ts,c,hit⟩ := Vive.Analysis.Postorder.admits.mpr ok
    exact ⟨_,Vive.Analysis.Postorder.completed hit⟩
  · exact ⟨_,Vive.Analysis.Postorder.refused fail⟩

theorem Missing.refused (h : Missing p roots why) : ofRoots roots (typeDependencies p) = .error why :=
  let ⟨_,_,fail⟩ := h
  Vive.Analysis.Postorder.refusal fail

private theorem origin {todo seen xs culprit} (run : Refusal (typeDependencies p) todo seen xs culprit why)
    (seeds : ∀ t ∈ todo, Required p.records roots t) : Required p.records roots culprit := by
  induction run with
  | stop => exact seeds _ List.mem_cons_self
  | skip _ _ ih => exact ih (fun _ m => seeds _ (List.mem_cons_of_mem _ m))
  | visit _ lookup _ ih =>
    refine ih fun y m => ?_
    rcases List.mem_append.mp m with h | h
    · exact .child (seeds _ List.mem_cons_self) ((Native.Layout.child lookup).mp h)
    · exact seeds _ (List.mem_cons_of_mem _ h)

theorem Missing.culprit (h : Missing p roots why) :
    ∃ prior t, Refusal (typeDependencies p) roots [] (prior++[t]) t why ∧
      (∀ x ∈ prior, Native.Layout.Represented p.records x) ∧
      Required p.records roots t ∧ typeDependencies p t = .error why := by
  obtain ⟨tried,t,fail⟩ := h
  obtain ⟨prior,rfl,known,why_⟩ := fail.first (by simp)
  exact ⟨prior,t,fail,fun x m => Native.Layout.represented.mp (known x m),origin fail (fun _ m => .root m),why_⟩

private theorem Missing.layout (h : Missing p roots why) : Native.Layout.make p roots = .error why := by
  simp only [Native.Layout.make]
  rw [h.refused]; rfl

theorem types_error (nom : Admitted p.records) : reachableTypes p roots = .error why ↔ Missing p roots why := by
  constructor
  · intro h
    rcases inspected nom roots with good | ⟨e,bad⟩
    · obtain ⟨_,read⟩ := Native.Layout.reachableTypes_iff.mpr good
      rw [read] at h; cases h
    unfold reachableTypes at h
    rw [bad.refused] at h
    cases h
    exact bad
  · intro h; unfold reachableTypes; rw [h.refused]; rfl

def Failed (p : Checked) (roots : List Ty) (why : String) :=
  Missing p roots why ∨ (Native.Layout.Declared p.records roots ∧ Native.Layout.InlineCycle p roots ∧
    why = "recursive inline native layout")

theorem layout_error (nom : Admitted p.records) : Native.Layout.make p roots = .error why ↔ Failed p roots why := by
  constructor
  · intro failure
    rcases inspected nom roots with ok | ⟨reason,bad⟩
    · by_cases cycle : Native.Layout.InlineCycle p roots
      · have reject := (Native.Layout.inline_error ok).mpr cycle
        exact .inr ⟨(Native.Layout.declared nom).mp ok,cycle,Except.error.inj (failure.symm.trans reject)⟩
      · obtain ⟨_,read⟩ := Native.Layout.make_iff.mpr ⟨ok,cycle⟩
        rw [read] at failure; cases failure
    · cases Except.error.inj (bad.layout.symm.trans failure)
      exact .inl bad
  · rintro (bad | ⟨ok,loop,rfl⟩)
    · exact bad.layout
    · exact (Native.Layout.inline_error ((Native.Layout.declared nom).mpr ok)).mpr loop

end ViveProofs.Packages.Records.Diagnostics
