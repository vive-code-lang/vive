-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Declared
import ViveProofs.ControlFlow.Resolution
import ViveProofs.Diagnostics.Dispatch

/-! The source declarations fix the initial range of labels. Dispatch
    creates fresh labels for the blocks appended to that same body. -/
namespace ViveProofs.ControlFlow

open Vive.Core Check

private theorem checked {p : α → Prop} {xs : List α} {step : α → PUnit → Result (ForInStep PUnit)}
    (ok : forIn xs () step = .ok ()) (h : ∀ x t, step x () = .ok t → t = .yield () ∧ p x) :
    ∀ x ∈ xs, p x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.forIn_cons] at ok
    obtain ⟨v,head,tail⟩ := Result.bind_ok ok
    obtain ⟨rfl,good⟩ := h x v head
    exact List.forall_mem_cons.mpr ⟨good,ih tail⟩

theorem declared (ok : checkDecl p d concrete = .ok ()) (leaf : d.nativeLeaf = none)
    (body : d.isMethod = false) : Labelled d := by
  unfold checkDecl at ok
  simp only [Proc.foreignSymbol,leaf,body,Bool.false_eq_true,if_false,pure_bind] at ok
  repeat' obtain ⟨_,last,ok⟩ := Result.bind_ok ok
  have entry : 0 < d.body.size := by
    by_cases empty : d.body.isEmpty
    · rw [if_pos empty] at ok; contradiction
    · rw [Array.isEmpty_iff_size_eq_zero] at empty; omega
  refine ⟨entry, checked last ?_⟩
  rintro ⟨name,pc⟩ t hit
  dsimp only at hit
  split at hit <;> first | contradiction | exact ⟨(Except.ok.inj hit).symm,by assumption⟩

private theorem install (d : Proc) (plan : Diagnostics.Dispatch.Plan) (good : Labelled d) :
    Labelled (Diagnostics.Dispatch.applyPlan d plan) := by
  unfold Diagnostics.Dispatch.applyPlan Dispatch.install
  split
  · exact good
  · refine ⟨by have := good.entry; simp; omega,?_⟩
    intro item h
    have old := good.labels
    simp only [List.mem_append,List.mem_mapIdx] at h
    simp only [Array.size_append,Array.set!_eq_setIfInBounds,Array.size_setIfInBounds,Array.size_map]
    rcases h with here | ⟨i,bound,rfl⟩
    · have := old item here; omega
    · simp only [Array.length_toList] at bound
      simp; exact bound

theorem dispatched (labels : Labelled d) (ok : Check.dispatch scope d = .ok out) : Labelled out := by
  have each (xs : List Diagnostics.Dispatch.Plan) : ∀ s, Labelled s → Labelled (xs.foldl Diagnostics.Dispatch.applyPlan s) := by
    induction xs with
    | nil => exact fun _ h => h
    | cons x xs ih => exact fun s h => ih _ (install s x h)
  rw [Diagnostics.Dispatch.dispatch_eq] at ok
  cases got : (List.range d.body.size).mapM (Diagnostics.Dispatch.read scope d) <;>
    simp [got,Except.map] at ok
  subst out
  exact each _ d labels

end ViveProofs.ControlFlow
