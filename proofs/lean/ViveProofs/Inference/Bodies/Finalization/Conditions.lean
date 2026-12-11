-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Agreement
import ViveProofs.Inference.Bodies.Finalization.Mono
import ViveProofs.Inference.Bodies.Finalization.Shared

/-! The independent constant predicate examines the
    resolved types and targets at source sites. The
    evaluator needs only this chart and the set of
    expressions whose values are stored. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open Inference.Package.Intervals
open NumericRequirements (Legal)

def view (env : TypeEnv) (w : Work) (stored_ : Std.HashSet Key) (c : Chart) : Folding.View :=
  ⟨w.path,env,stored_,none,c.sites⟩

def Permitted (env : TypeEnv) (w : Work) (stored_ : Std.HashSet Key) (c : Chart) :=
  ∀ d, Legal d → (Folding.body (view env w stored_ c) (Finalization.body w)).accepts d

private theorem domain : Legal (.interval 0 0) := ⟨by decide,by decide,by decide,by decide⟩

theorem evaluated (mono : Mono q) (row : Inferred) (σ : Assignment) :
    (∃ f, ground q row σ = .ok f) ↔ Permitted q.env row.work row.stored (chart q row σ) := by
  let v := values row (Persistence.signature q row.work) σ
  let c : Constants := ⟨row.work.path,q.env,row.stored,v.exprs,q.binder?,q.needs⟩
  have config : OrdinaryConstants c := mono
  have visible_ : Folding.view c = view q.env row.work row.stored (chart q row σ) := by
    unfold Folding.view view
    have no : c.binder? = none := mono.1
    rw [no]
    congr 1
    exact expression_map row σ
  have test (d : NumericDomain) (leg : Legal d) : (∃ f, ground q row σ = .ok f) ↔
      (Folding.body (view q.env row.work row.stored (chart q row σ)) (Finalization.body row.work)).accepts d := by
    rw [←visible_,←computes config d leg]
    change (∃ f, ground q row σ = .ok f) ↔ ∃ u, fold q row v = .ok u
    unfold ground
    change (∃ f, (fold q row v >>= fun c => pure (make row v c _)) = .ok f) ↔ _
    cases fold q row v <;> simp [Bind.bind,pure,Except.bind,Except.pure]
  exact ⟨fun ok d leg => (test d leg).mp ok,fun h => (test _ domain).mpr (h _ domain)⟩

def Ready (q : Problem) (row : Inferred) (c : Chart) := Common q row c ∧ Permitted q.env row.work row.stored c

theorem agrees_with {q : Problem} (mono : Mono q) (row : Inferred) (chosen : Chart) :
    (∃ f z, Parser.Reads (Elaboration.finish row) q f z ∧ visible f = chosen) ↔ Ready q row chosen := by
  obtain ⟨σ,m⟩ := inhabited q
  constructor
  · rintro ⟨f,z,h,rfl⟩
    have co := common h
    have result_ := ((finish_model m row f).mp ⟨z,h⟩).2
    exact ⟨co,(co σ m) ▸ (evaluated mono row σ).mp ⟨f,result_⟩⟩
  · rintro ⟨co,h⟩
    obtain ⟨f,done_⟩ := (evaluated mono row σ).mpr ((co σ m).symm ▸ h)
    obtain ⟨z,ok⟩ := (finish_model m row f).mpr ⟨co.determines m,done_⟩
    exact ⟨f,z,ok,(observed done_).trans (co σ m)⟩

end ViveProofs.Inference.Bodies.Finalization
