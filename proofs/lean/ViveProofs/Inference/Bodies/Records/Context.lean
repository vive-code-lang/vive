-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Syntax
import ViveProofs.Inference.Bodies.Term

/-! A fully resolved incoming table and lexical scope give
    all solutions the same receiver type for a grounded
    expression. Records contain ordinary nominal members. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

structure Layout (env : TypeEnv) : Prop where
  hosts : env.hosts.isEmpty
  residents : env.residents = {}
  record : ∀ t, env.isRecord t → Ordinary env t
  members : ∀ t p, p ∈ env.fields t → Ordinary env p.2

def Procedure (env : TypeEnv) (allowed : Token → Prop) (n : Token) := allowed n ∧ constructor? env n.text = none

def Uniform (q : Problem) := ∀ σ τ, Model q.store σ → Model q.store τ → world q σ = world q τ

theorem Uniform.after (h : Uniform q) (next : Change q z cs) : Uniform z := by
  intro σ τ l r
  rw [same_world next.same]
  exact h σ τ (next.preserves σ l) (next.preserves τ r)

structure Context (env : TypeEnv) (allowed : Token → Prop) (q : Problem) : Prop where
  matches_ : q.env = env
  layout : Layout env
  basic : Bodies.Context (Procedure env allowed) q
  uniform : Uniform q

theorem Context.after (ctx : Context env allowed q) (step : Change q z cs) : Context env allowed z :=
  ⟨step.same.env.trans ctx.matches_,ctx.layout,ctx.basic.after step,ctx.uniform.after step⟩

theorem Context.captures (ctx : Context env allowed q) : Captures q.store.size (world q) := ctx.basic.captures
theorem Context.ready (ctx : Context env allowed q) : Ready q := ctx.basic.ready

def basis (env : TypeEnv) (allowed : Token → Prop) : Basis World :=
  ⟨Context env allowed,world,Context.ready,Context.captures,Context.after,same_world⟩

theorem known_result (h : Generated variableRead q (world q) (typing env e q.path) v z cs)
    (ground_ : Grounded e) (uniform : Uniform q) : ∃ t, (z.store.typeOf v).1 = some t := by
  obtain ⟨σ,m⟩ := (represents_model h.state.ready.valid).satisfiable
  refine ⟨σ v,(Unification.known_iff ..).mpr (fun τ n => ?_)⟩
  have l := h.sound τ n
  rw [uniform τ σ (h.state.preserves τ n) (h.state.preserves σ m)] at l
  exact ground_.unique l (h.sound σ m)

theorem Layout.declared (h : Layout env) (hit : constructor? env n = some t) : Ordinary env t := by
  unfold constructor? at hit
  dsimp only at hit
  split at hit
  · obtain rfl := Option.some.inj hit
    exact h.record _ (by assumption)
  · cases hit

theorem selected (eq : q.env = env) (hit : constructor? env n.text = some t) : Calls.Named (scope q) n (.record t) := by
  unfold constructor? at hit
  dsimp only at hit
  split at hit
  · simp only [Calls.Named,scope,eq]
    exact ⟨by assumption,Option.some.inj hit⟩
  · cases hit

theorem Layout.found (h : Layout env) (hit : fieldType env t n = some ty) : Ordinary env ty := by
  obtain ⟨p,seen,rfl⟩ := Option.map_eq_some.mp hit
  exact h.members _ p (Array.mem_of_find?_eq_some seen)

end ViveProofs.Inference.Bodies.Records
