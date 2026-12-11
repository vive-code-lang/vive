-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Records.Places

/-! The receiver is fixed before its field is selected.
    Nested reads follow the original receiver and use
    the declaration of each selected field. -/
namespace ViveProofs.Inference.Bodies.Records
open Vive.Surface Vive.Surface.Elaboration Unification

theorem projects {e : Expr} (ctx : Context env allowed q) (ground_ : Grounded e)
    (term : Defines variableRead q (world q) (typing env e q.path) (place e q)) (n : Token) :
    Defines variableRead q (world q) (typing env (.field e n) q.path) (place (.field e n) q) := by
  rw [member_iff,ordinary_place ctx,plainPlace.eq_def]
  apply Defines.bind ctx.captures term
  intro i z cs h
  obtain ⟨ty,hit⟩ := known_result h ground_ ctx.uniform
  let msg := "record projection requires an exact input contract; add an annotation"
  obtain ⟨y,ok,step,preserve⟩ := determined h.state.ready hit e.site msg
  let input := extended (world q) variableRead i
  change Defines variableRead z input (memberRule env n) (EStateM.bind (known e.site i msg) _ z)
  rw [EStateM.bind,ok]
  have force : ∀ σ, Model y.store σ → (input σ).2 = ty :=
    fun σ m => (Unification.known_iff ..).mp hit σ (step.preserves σ m)
  have read := (selectField ((ctx.after h.state).after step) n ty force).enter step preserve
  obtain ⟨name,rfl⟩ := (h.state.ready.anchors _ _ hit).1
  simp [ctx.layout.residents]
  exact read

theorem projected_read {e : Expr} (expected : Option Var) (ready : Ready q) (ty : Ty) (hit : (q.store.typeOf i).1 = some ty) :
    ∃ y, projected e expected i q = .ok i y ∧ Change q y [] ∧ ∀ σ, Model q.store σ → Model y.store σ := by
  let msg := "unresolved numeric contract; add an annotation"
  obtain ⟨y,ok,step,preserve⟩ := determined ready hit e.site msg
  refine ⟨y,?_,step,preserve⟩
  obtain ⟨name,rfl⟩ := (ready.anchors _ _ hit).1
  unfold projected
  change EStateM.bind (known e.site i msg) _ q = _
  rw [EStateM.bind,ok]
  rfl

theorem project_core (ctx : Context env allowed q) (ground_ : Grounded e)
    (term : Defines variableRead q (world q) (typing env (.field e n) q.path) (place (.field e n) q)) (expected : Option Var) :
    Defines variableRead q (world q) (typing env (.field e n) q.path) (expressionCore (.field e n) expected q) := by
  let val := Expr.field e n
  let spec := typing env val q.path
  have next : Defines variableRead q (world q) (spec.then (Rule.value Prod.snd)) ((place val >>= projected val expected) q) := by
    apply Defines.bind ctx.captures term
    intro i z cs h
    obtain ⟨ty,hit⟩ := known_result h (.field ground_) ctx.uniform
    obtain ⟨y,ok,step,preserve⟩ := projected_read (e := val) expected h.state.ready ty hit
    rw [ok]
    exact defines_value step preserve (Nat.lt_of_lt_of_le h.result step.size) (fun _ => rfl)
  rw [expressionCore.eq_def]
  exact next.congr (by
    intro σ t ds
    constructor
    · rintro ⟨_,_,_,read,⟨rfl,rfl⟩,rfl⟩; simpa [spec,val] using read
    · intro k; exact ⟨t,ds,[],k,⟨rfl,rfl⟩,by simp⟩)

end ViveProofs.Inference.Bodies.Records
