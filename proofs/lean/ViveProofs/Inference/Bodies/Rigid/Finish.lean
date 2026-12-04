-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Occurrences.Rows.Source
import ViveProofs.Inference.Bodies.Finalization.Agreement
import ViveProofs.Inference.Package.Intervals.Summary

/-! For a rigid numeric binder, a candidate interval passes finalization
    precisely when the row has a common type at every site and the
    interval admits both the preceding operations and the constants. -/
namespace ViveProofs.Inference.Bodies.Rigid
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Package.Intervals
open NumericRequirements (Legal)
open Occurrences.Rows (Report emitted)
open Finalization (visible)

def view (env : TypeEnv) (a : Ty) (w : Work) (r : Report) : Folding.View :=
  ⟨w.path,env,r.stored,some a,r.chart.sites⟩

def Fits (env : TypeEnv) (a : Ty) (w : Work) (r : Report) (d : NumericDomain) :=
  (Folding.body (view env a w r) (Finalization.body w)).accepts d

theorem finish_domain (rigid : q.binder? = some a) (legal : Legal d)
    (run : Parser.Reads (Elaboration.finish row) q f z) :
    z.needs.accepts d ↔ q.needs.accepts d ∧ Fits q.env a row.work ⟨visible f,row.stored⟩ d := by
  obtain ⟨sites,_,out,_,fold_,needs,table⟩ := collected run (by simp [rigid])
  have ok := Folding.constants_out fold_
  have same := congrArg Folding.View.sites ok.view
  have v : view q.env a row.work ⟨visible f,row.stored⟩ = Folding.view (Inference.Package.Intervals.context row q sites) := by
    simp only [view,visible,table,Folding.view,Inference.Package.Intervals.context,rigid]
    exact congrArg (Folding.View.mk _ _ _ _) same
  rw [needs,ok.domains d legal,Fits,v]
  rfl

theorem evaluates (rigid : q.binder? = some a) (legal : Legal d)
    (prior : q.needs.accepts d) (fit : Fits q.env a row.work (emitted q row σ) d) :
    ∃ f, Finalization.ground q row σ = .ok f := by
  let v := Finalization.values row (Persistence.signature q row.work) σ
  let c : Constants := ⟨row.work.path,q.env,row.stored,v.exprs,q.binder?,q.needs⟩
  have eq : Folding.view c = view q.env a row.work (emitted q row σ) := by
    simp only [Folding.view,c,view,emitted,rigid]
    exact congrArg (Folding.View.mk _ _ _ _) (Finalization.expression_map row σ)
  unfold Fits at fit
  obtain ⟨out,done_,_⟩ := (Folding.constants_iff c (Finalization.body row.work) legal).mpr ⟨prior,eq.symm ▸ fit⟩
  change Finalization.fold q row v = .ok out at done_
  refine ⟨Finalization.make row v out (σ (Persistence.signature q row.work).result),?_⟩
  unfold Finalization.ground
  dsimp only
  rw [done_]
  rfl

def Common (q : Problem) (row : Inferred) (r : Report) :=
  ∀ σ, Model q.store σ → emitted q row σ = r

theorem finalize (rigid : q.binder? = some a) (legal : Legal d) (row : Inferred) (r : Report) :
    (∃ f z, Parser.Reads (Elaboration.finish row) q f z ∧ r = ⟨visible f,row.stored⟩ ∧ z.needs.accepts d) ↔
      Common q row r ∧ q.needs.accepts d ∧ Fits q.env a row.work r d := by
  constructor
  · rintro ⟨f,z,ok,rfl,fit⟩
    refine ⟨?_,(finish_domain rigid legal ok).mp fit⟩
    intro σ m
    rw [emitted,Finalization.common ok σ m]
  · rintro ⟨all,prior,fit⟩
    obtain ⟨σ,m⟩ := Finalization.inhabited q
    have co : Finalization.Common q row r.chart := fun τ h => congrArg Report.chart (all τ h)
    obtain ⟨f,done_⟩ := evaluates rigid legal prior ((all σ m).symm ▸ fit)
    obtain ⟨z,ok⟩ := (Finalization.finish_model m row f).mpr ⟨co.determines m,done_⟩
    have eq : r = ⟨visible f,row.stored⟩ := by rw [Finalization.observed done_,←all σ m]; rfl
    exact ⟨f,z,ok,eq,(finish_domain rigid legal ok).mpr ⟨prior,eq ▸ fit⟩⟩

end ViveProofs.Inference.Bodies.Rigid
