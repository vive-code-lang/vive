-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Headers.Policy

/-! A return is either authored, inherited from the declared contract,
    or inferred on a private monomorphic statement body with ordinary
    parameters and omitted effects. Header legality is a predicate on
    the resolved syntax, type environment and external names. -/

namespace ViveProofs.Inference.Headers

open Vive.Surface Vive.Surface.Elaboration
open Unification

def InferredResult (w : Work) :=
  w.decl.isPublic = false ∧ w.function.typeParameters = #[] ∧
    (∃ body, w.function.body = .statements body) ∧
    (∀ p ∈ w.function.params, p.mode = .value) ∧ w.function.effects = none

def Transportable : Ty → Prop
  | .view _ | .host _ => False
  | _ => True

def DeclaredResult (env : TypeEnv) (name : String) (ty : Ty) :=
  Transportable ty ∧ ∀ tag ∈ env.alternatives ty, tag.1 ≠ name

def ResultOK (env : TypeEnv) (w : Work) :=
  match w.function.result with
  | none => (∃ t, env.signatures[w.decl.name.text]? = some t) ∨ InferredResult w
  | some r => DeclaredResult env w.decl.name.text (env.resolve r)

def nativeProvider (ext : Std.HashSet String) (w : Work) :=
  (w.function.body matches .signature | .provider ..) && !ext.contains w.decl.name.text

def Legal (env : TypeEnv) (ext : Std.HashSet String) (w : Work) :=
  (w.function.params.toList.map (·.name.text)).Nodup ∧
    (∀ p ∈ w.function.params, ParameterOK w env (nativeProvider ext w) p) ∧ ResultOK env w

private theorem value_modes (params : Array ParamDecl) :
    params.all (·.mode == .value) = true ↔ ∀ p ∈ params, p.mode = .value := by
  simp only [Array.all_eq_true_iff_forall_mem, beq_iff_eq]

private theorem inferred_iff (w : Work) :
    (!w.decl.isPublic && w.function.typeParameters.isEmpty && (w.function.body matches .statements _) &&
      w.function.params.all (·.mode == .value) && w.function.effects.isNone) = true ↔ InferredResult w := by
  unfold InferredResult
  simp only [Bool.and_eq_true, value_modes]
  cases w.function.body <;> simp [and_assoc]

private theorem name_free (tags : Array (String × α)) (name : String) :
    tags.any (·.1 == name) = false ↔ ∀ tag ∈ tags, tag.1 ≠ name := by
  rw [Array.any_eq_false]
  simp only [beq_iff_eq]
  constructor
  · intro h x mem
    obtain ⟨i, b, rfl⟩ := Array.mem_iff_getElem.mp mem
    exact h i b
  · exact fun h i b => h _ (Array.getElem_mem b)

private theorem descriptor (t : Ty) :
    (t matches .view _ | .host _) = false ↔ Transportable t := by cases t <;> simp [Transportable]

theorem result_iff (env : TypeEnv) (w : Work) (path : String) :
    Succeeds (w.checkedResult env path) ↔ ResultOK env w := by
  unfold Work.checkedResult ResultOK
  cases e : w.function.result <;> simp only [e, pure_bind]
  · rw [← inferred_iff]
    cases env.signatures[w.decl.name.text]? <;> simp only [pure_bind, fail_bind, requires, succeeds_pure, and_true]
    all_goals cases w.function.body <;> simp
  · rename_i ty
    unfold DeclaredResult
    rw [← descriptor, ← name_free]
    simp only [pure_bind, fail_bind, denies, succeeds_pure, and_true, Bool.not_eq_true]
    cases env.resolve ty <;> rfl

end ViveProofs.Inference.Headers
