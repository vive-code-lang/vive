-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Predicates.Rules
import ViveProofs.Inference.Predicates.Context
import ViveProofs.Inference.Returns
import ViveProofs.Scheduling.Scope.Pending

/-! A logical expression requires both operands to have type
    Bool. The conditional right operand preserves the live
    observation set within the ordinary expression profile. -/
namespace ViveProofs.Inference.Predicates
open Vive.Surface Vive.Surface.Elaboration Unification

private def right (s : Site) (b : Expr) (v : Var) : Solve Var := do
  let pending := (←get).pending
  discard <| expression b (some v)
  samePending b.site pending
  note s v

private def operands (s : Site) (a b : Expr) (v : Var) := expression a (some v) >>= fun _ => right s b v

private theorem method {t : Token} (ok : logical t.text) :
    expression (.binary t a b) = (fresh (some boolTy) >>= fun v => operands t.toSite a b v) := by
  unfold logical at ok
  rw [expression_none,expressionCore,binaryExpr.eq_def]
  simp only [ok,↓reduceIte,bind_pure,discard_then,operands,right]

private theorem finish {basis : Basis γ} (uses : InContext b r basis) (ctx : basis.supports q) (bool : Holds q i boolTy) :
    Defines variableRead q (basis.read q) (ascribed (r q.path) boolTy) (right site b i q) := by
  let second := samePending b.site q.pending >>= fun _ => note site i
  have eq : right site b i q = (expression b (some i) >>= fun _ => second) q := by
    simp only [right,discard_then]
    rfl
  rw [eq]
  let done_ : Rule (γ × Ty) Ty := Rule.value fun _ => boolTy
  have s := bool.check uses ctx
  have h := Defines.bind (next := fun _ => second) (after := done_) (right := variableRead) (basis.captures ctx) s (by
    intro v z _ step
    have haveok : samePending b.site q.pending z = .ok () z := by
      apply Scheduling.Scope.samePending_iff.mpr
      exact ⟨(by rw [step.state.same.pending]; exact fun _ => Iff.rfl),rfl⟩
    have run : second z = note site i none z := by simp only [second,Bind.bind,EStateM.bind,haveok]
    change Defines _ _ _ _ (second z)
    rw [run]
    exact (bool.grow step.state).note step.state.ready _ site)
  exact h.congr (by
    intro σ v ds
    by_cases is_ : v = boolTy <;> simp [Rule.then,Rule.value,done_,ascribed,is_,and_assoc])

private theorem holds {basis : Basis γ} (left : InContext a l basis) (rhs : InContext b r basis) (ctx : basis.supports q)
    (bool : Holds q v boolTy) : Defines variableRead q (basis.read q) (l.binary r logicRule q.path) (operands site a b v q) := by
  let after : Rule (γ × Ty) Ty := fun g => ascribed (r q.path) boolTy g.1
  have s := bool.check left ctx
  have h := Defines.bind (next := fun _ => right site b v) (after := after) (right := variableRead) (basis.captures ctx) s (by
    intro _ z cs d
    have k := finish (site := site) rhs (basis.after ctx d.state) (bool.grow d.state)
    exact k.congr (by simp [after,extended,d.state.same.path,basis.same d.state.same]))
  exact h.congr (by
    intro σ t ds
    constructor
    · rintro ⟨_,xs,ys,⟨one,rfl⟩,⟨two,rfl⟩,rfl⟩
      exact ⟨_,_,xs,ys,[],one,two,⟨rfl,rfl,rfl,rfl⟩,by simp⟩
    · rintro ⟨_,_,xs,ys,_,one,two,⟨rfl,rfl,rfl,rfl⟩,rfl⟩
      exact ⟨_,xs,ys,⟨one,rfl⟩,⟨two,rfl⟩,by simp⟩)

theorem logic_generates {t : Token} (ok : logical t.text) {basis : Basis γ}
    (lhs : InContext a l basis) (rhs : InContext b r basis) :
    Generates (expression (.binary t a b)) (l.binary r logicRule) basis := by
  intro q ctx
  rw [method ok]
  let after : Rule (γ × Ty) Ty := fun g => l.binary r logicRule q.path g.1
  have fst := fresh_defines (ctx := basis.read q) (want := some boolTy) (basis.ready ctx) (by simpa using (basis.ready ctx).boolean)
  have h := Defines.bind (next := operands t.toSite a b) (after := after) (right := variableRead) (basis.captures ctx) fst (by
    intro v z _ d
    have k := holds (site := t.toSite) lhs rhs (basis.after ctx d.state) (hold d)
    exact k.congr (by simp [after,extended,d.state.same.path,basis.same d.state.same]))
  exact h.congr (by simp [after,Rule.then,Rule.anchor,and_assoc])

end ViveProofs.Inference.Predicates
