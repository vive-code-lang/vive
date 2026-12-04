-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Rules

/-! Both operands of a logical operator check against the
    same Boolean cell. The conditional operand preserves
    pending observations in the lexical profile. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

theorem Moves.grow (h : Moves q z cs phase) (b : Predicates.Holds q i t) : Predicates.Holds z i t :=
  ⟨Nat.lt_of_lt_of_le b.bound h.size,fun σ m => b.value σ (h.models m)⟩

theorem fixed (b : Predicates.Holds q i t) (uses : Expected heads e spec_) (ctx : Input heads q) :
    Describes variableRead q (world q) (ascribed (spec_ q.path) t) (expression e (some i) q) :=
  (uses q i ctx b.bound).congr_model (by intro σ m; simp [against,expected,ascribed,b.value σ m])

private theorem right (use : Expected heads e spec_) (ctx : Input heads q) (b : Predicates.Holds q i boolTy) :
    Describes variableRead q (world q) (ascribed (spec_ q.path) boolTy) (Predicates.right site e i q) := by
  let next := samePending e.site q.pending >>= fun _ => note site i
  have eq : Predicates.right site e i q = (expression e (some i) >>= fun _ => next) q := by
    simp only [Predicates.right,discard_then]
    rfl
  rw [eq]
  let after : Rule (World × Ty) Ty := Rule.value fun _ => boolTy
  have h := Describes.follow (next := fun _ => next) (after := after) (right := variableRead) ctx.captures (fixed b use ctx) (by
    intro _ z _ _ step
    have haveok : samePending e.site q.pending z = .ok () z := by
      apply Scheduling.Scope.samePending_iff.mpr
      have p : z.pending = q.pending := step.move.same.pending
      exact ⟨(by rw [p];exact fun _ => Iff.rfl),rfl⟩
    have run : next z = note site i none z := by simp only [next,Bind.bind,EStateM.bind,haveok]
    change Defines _ _ _ _ (next z)
    rw [run]
    exact (step.move.grow b).note step.move.ready _ site)
  exact h.congr (by
    intro σ ⟨v,hs⟩ ds
    by_cases is_ : v = boolTy <;> simp [follow,Rule.value,after,ascribed,is_,and_assoc])

private theorem operands (left : Expected heads a l) (rhs : Expected heads b r) (ctx : Input heads q)
    (bool : Predicates.Holds q v boolTy) :
    Describes variableRead q (world q) (pair l r Predicates.logicRule q.path) (Predicates.operands site a b v q) := by
  let after : Policy (World × Ty) Ty := fun g => ascribed (r q.path) boolTy g.1
  have h := Describes.bind (next := fun _ => Predicates.right site b v) (after := after)
    (right := variableRead) ctx.captures (fixed bool left ctx) (by
      intro _ z _ _ d
      have k := right (site := site) rhs (ctx.after d.move) (d.move.grow bool)
      exact k.congr (by simp [after,extended,d.move.path,d.move.world]))
  apply h.congr
  intro σ ⟨t,items⟩ ds
  constructor
  · rintro ⟨_,l_,r_,xs,ys,⟨one,lv⟩,⟨two,rv⟩,hi,rfl⟩
    exact ⟨_,_,l_,r_,xs,ys,[],one,two,⟨lv,rv,rv,rfl⟩,hi,by simp⟩
  · rintro ⟨_,_,l_,r_,xs,ys,_,one,two,⟨lv,rv,out,rfl⟩,hi,rfl⟩
    cases rv.trans out.symm
    exact ⟨_,l_,r_,xs,ys,⟨one,lv⟩,⟨two,out⟩,hi,by simp⟩

theorem logical (ok : Predicates.logical t.text) (lhs : Expected heads a l) (rhs : Expected heads b r) :
    Free heads (expression (.binary t a b)) (pair l r Predicates.logicRule) := by
  intro q ctx
  rw [Predicates.method ok]
  let after : Policy (World × Ty) Ty := fun g => pair l r Predicates.logicRule q.path g.1
  have fst := fresh_defines (ctx := world q) (want := some boolTy) ctx.ready (by simpa using ctx.ready.boolean)
  have h := begin_ (next := Predicates.operands t.toSite a b) (after := after) (right := variableRead) ctx.captures fst (by
    intro v z _ d
    have k := operands (site := t.toSite) lhs rhs (ctx.after (erased d.state)) (Predicates.hold d)
    exact k.congr (by simp [after,extended,d.state.same.path,same_world d.state.same]))
  exact h.congr (by simp [after,proceed,Rule.anchor,and_assoc])

end ViveProofs.Inference.Bodies.Conversions
