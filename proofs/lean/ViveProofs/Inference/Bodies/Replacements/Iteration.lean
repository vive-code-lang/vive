-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Replacements.Round

/-! The terminating worklist extends every joint source
    model on the original cells. At exhaustion, all models
    of the accumulated forest and final deferred edges
    support the program, and its value facts are installed. -/
namespace ViveProofs.Inference.Bodies.Replacements
open Vive.Surface Vive.Surface.Elaboration Unification

open PrivateInputs (Data Agenda run initial observedType)
open Discovery (width language fits)
open Headers (declarations)

structure Final (plan : Conversions.Heads) (lang : Discovery.Language) (ws : Array Work) (z : Data) : Prop where
  env : z.types = lang.calls.env
  complete : ∀ τ, Satisfied z τ → joint plan lang ws τ
  saturated : Saturated z

theorem iteration (catalog : Catalog plan lang ws) {q : Data} {w : Agenda} (h : Running plan lang ws q w σ) :
    ∃ z τ, run (declarations ws) q w = z.forest ∧ Arrival q z σ τ ∧ Final plan lang ws z := by
  induction q,w using run.induct (declarations ws) generalizing σ with
  | case1 q w empty_ =>
    rw [Discovery.run_empty empty_]
    have cov : Covered plan lang ws q [] := empty_ ▸ h.covered
    exact ⟨q,σ,rfl,.refl h.model,congrArg (fun l => l.calls.env) h.language,fun _ m => cov.all m,h.saturated empty_⟩
  | case2 q w i rest next =>
    rename_i ih
    obtain ⟨τ,a,ready⟩ := step catalog h next
    obtain ⟨v,υ,eq,b,full⟩ := ih ready
    exact ⟨v,υ,(Discovery.run_cons next).trans eq,a.then b,full⟩

def Solves (plan : Conversions.Heads) (q : Data) (ws : Array Work) (σ : Assignment) := fits q σ ∧ joint plan (language q) ws σ

def result (q : Data) (ws : Array Work) := run (declarations ws) q (initial q.forest (declarations ws).size)

theorem evaluate {q : Data} (h : Input plan q) (start : q.deferred = {})
    (catalog : Catalog plan (language q) ws) (model : Solves plan q ws σ) :
    ∃ z τ, result q ws = z.forest ∧ Arrival q z σ τ ∧ Final plan (language q) ws z := by
  apply iteration catalog
  refine ⟨h,rfl,no_edges start model.1,model.2,?_,fun _ => saturated_first start⟩
  intro i skipped _ _ hi
  have waiting : i ∈ (initial q.forest (declarations ws).size).todo := by
    change i ∈ List.range (declarations ws).size
    simpa [declarations]
  exact (skipped waiting).elim

def Required (plan : Conversions.Heads) (q : Data) (ws : Array Work) (i : Var) (t : Ty) := ∀ σ, Solves plan q ws σ → σ i = t

theorem justified {q : Data} (h : Input plan q) (start : q.deferred = {}) (catalog : Catalog plan (language q) ws)
    (b : i < width q) (found : observedType (result q ws) i = some t) : Required plan q ws i t := by
  intro σ model
  obtain ⟨z,τ,eq,m,_⟩ := evaluate h start catalog model
  rw [eq,Discovery.Replacement.observed_iff] at found
  exact (m.extension.agreement i b).symm.trans (found τ m.extension.satisfies.1)

theorem value_report {q : Data} (h : Input plan q) (start : q.deferred = {}) (catalog : Catalog plan (language q) ws)
    (compatible : ∃ σ, Solves plan q ws σ) (value : PrivateInputs.valueAnchor q.types t) (req : Required plan q ws i t) :
    observedType (result q ws) i = some t := by
  obtain ⟨σ,model⟩ := compatible
  obtain ⟨z,_,eq,m,final⟩ := evaluate h start catalog model
  rw [eq]
  apply final.saturated i t (by rw [final.env]; exact value)
  exact fun τ s => req τ ⟨m.keeps τ s.1,final.complete τ s⟩

end ViveProofs.Inference.Bodies.Replacements
