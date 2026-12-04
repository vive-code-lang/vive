-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Observe

/-! Every model of the current body's equations gives a
    replacement its destination type. A known destination
    supplies this type directly. An open destination learns
    the relation through its recorded pair. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Snapshot probe replacement observe)
open Discovery (fits width)
open Discovery.Replacement (remember)

def deferred (q : Snapshot old) (dst : Var) (e : Expr) :=
  let pair := probe e none false q
  remember pair.2 dst pair.1

def ReadAs (plan : Conversions.Heads) (q : PrivateInputs.Data) (w : World) (path : String) (e : Expr) (i : Var) :=
  fun τ => Reads plan q w path e τ (τ i)

private theorem deferred_read {q : Snapshot old} (ctx : Start plan q σ w) (b : dst < width q)
    (form : Term plan.allowed e) (term : Conversions.Value plan.target p w e (σ dst) ks ds) :
    Trace plan q (deferred q dst e) σ w (ReadAs plan q w p e dst) ∧ view (deferred q dst e) = view q := by
  let pair := probe e none false q
  have r := free ctx form term
  obtain ⟨τ,m,val⟩ := r.extends_ ctx.input ctx.satisfies
  have progress_ := r.progress ctx.input
  have placed : Start plan pair.2 τ w := ⟨progress_.input,m.satisfies,m.places ctx.input r.same ctx.places⟩
  have same_ : τ dst = τ pair.1 := (m.agreement dst b).trans val.symm
  have add := edge placed (progress_.extended b) r.read.allocated same_
  exact ⟨((r.trace ctx).then m add).congr (by rintro υ ⟨src,eq⟩; unfold ReadAs; rw [eq]; exact src),r.same⟩

private theorem received {q : Snapshot old} (ctx : Start plan q σ w) (form : Term plan.allowed e)
    (term : Conversions.Value plan.target p w e (σ dst) ks ds) (kn : ∀ τ, fits q τ → τ dst = t) :
    Trace plan q (asType q e t).2 σ w (ReadAs plan q w p e dst) ∧ view (asType q e t).2 = view q := by
  rw [kn σ ctx.satisfies.1] at term
  have sample_ := against_type ctx form term
  have tr := sample_.trace ctx
  refine ⟨⟨tr.progress,tr.build,?_⟩,sample_.same⟩
  intro τ m
  obtain ⟨a,h⟩ := tr.reflect τ m
  unfold ReadAs
  rw [kn τ (tr.progress.active m).1,←h]
  exact a

theorem replacement_read {q : Snapshot old} {n : Token} (ctx : Start plan q σ w)
    (hit : q.locals[n.text]? = some dst) (form : Term plan.allowed e) (term : Conversions.Value plan.target p w e (σ dst) ks ds) :
    Trace plan q (replacement n e q).2 σ w (ReadAs plan q w p e dst) ∧ view (replacement n e q).2 = view q := by
  rw [Discovery.Replacement.replacement_of hit]
  let s := seen q dst
  have h := ctx.observe dst
  have progress_ := progress ctx.input dst
  cases status : (observe dst q).1 with
  | none =>
    obtain ⟨run,eq⟩ := deferred_read h (progress_.extended (ctx.input.locals _ _ hit)) form term
    exact ⟨run.observed ctx.input,eq⟩
  | some t =>
    have k (τ) (m : fits s τ) : τ dst = t := known status τ (((q.forest.find dst).preserves.models τ).mp m)
    obtain ⟨run,eq⟩ := received h form term k
    exact ⟨run.observed ctx.input,eq⟩

theorem write (form : Term plan.allowed e) : Step plan (.assign n e) := by
  intro old q w v c i σ ks ds flag ctx typed
  cases typed with
  | assignment slot mutable_ rhs =>
    have at_ : (view q σ _).locals n.text = _ := (ctx.places.symm ▸ slot)
    obtain ⟨dst,hit,t⟩ := Option.map_eq_some.mp at_
    rw [←t] at rhs
    obtain ⟨tr,eq⟩ := replacement_read ctx.toStart hit form rhs
    change Trace plan q (replacement n e q).2 σ _ (StepLaw plan q (replacement n e q).2 _ _ c i _ false)
    refine tr.congr ?_
    rintro τ ⟨_,_,src⟩
    unfold StepLaw property
    rw [eq]
    exact ⟨_,_,.assignment (by simp [view,Discovery.named,hit]) mutable_ src⟩

end ViveProofs.Inference.Bodies.Replacements
