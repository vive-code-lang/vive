-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Finalization.Result
import ViveProofs.Effects.Generation.Sites
import ViveProofs.Effects.Generation.Folding

/-! Source-visible information consists of types and call
    targets by expression site, types by binding site and
    the parameter and result types in the original order. -/
namespace ViveProofs.Inference.Bodies.Finalization
open Vive.Surface Vive.Surface.Elaboration Unification

open Persistence (signature)

abbrev SiteTypes := Key → Option (Ty × Option CallTarget)
abbrev Bindings := Key → Option Ty

@[ext] structure Chart where
  sites : SiteTypes
  bindings : Bindings
  params : Array (String × Ty)
  result : Ty

def sites (xs : SiteMap Slot) (σ : Assignment) : SiteTypes := fun k => xs[k]?.map fun r => (σ r.1,r.2)

def locals (xs : SiteMap Var) (σ : Assignment) : Bindings := fun k => xs[k]?.map σ

def chart (q : Problem) (row : Inferred) (σ : Assignment) : Chart :=
  let sig := signature q row.work
  ⟨sites row.exprs σ,locals row.bindings σ,params sig σ,σ sig.result⟩

def visible (f : CheckedFunction) : Chart :=
  ⟨ViveProofs.Effects.Generation.Folding.sites f.exprs,fun k => f.bindings[k]?,f.params,f.result⟩

theorem expression_map (row σ) : ViveProofs.Effects.Generation.Folding.sites (exprs row σ) = sites row.exprs σ := by
  funext k
  have eq := ViveProofs.Effects.Generation.Sites.rebuild row.exprs
    (fun _ x => (⟨σ x.1,none,x.2⟩ : ExprInfo)) k
  unfold ViveProofs.Effects.Generation.Folding.sites exprs
  rw [eq]
  simp [sites,Function.comp_def]

theorem binding_map (row σ) : (fun k => (bindings row σ)[k]?) = locals row.bindings σ := by
  funext k
  exact ViveProofs.Effects.Generation.Sites.rebuild row.bindings (fun _ i => σ i) k

theorem observed (ok : ground q row σ = .ok f) : visible f = chart q row σ := by
  unfold ground at ok
  obtain ⟨c,fold_,same⟩ := Vive.Core.Result.bind_ok ok
  cases Except.ok.inj same
  have eq := ViveProofs.Effects.Generation.Folding.unchanged fold_
  exact Chart.ext (eq.trans (expression_map ..)) (binding_map ..) rfl rfl

end ViveProofs.Inference.Bodies.Finalization
