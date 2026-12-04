-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Bodies.Conversions.Enter
import ViveProofs.Inference.Bodies.Conversions.Syntax

/-! With an expected result, a ground typing gains one
    equality. Each conversion still checks its operand
    using the unhinted lexical reader. -/
namespace ViveProofs.Inference.Bodies.Conversions
open Vive.Surface Vive.Surface.Elaboration Unification

def expected (spec : Policy γ Ty) : Policy (γ × Ty) Ty :=
  fun g out ds => spec g.1 out ds ∧ out.1 = g.2

def given (e : Expr) (spec : Policy γ Ty) : Policy (γ × Ty) Ty :=
  fun g out ds => spec g.1 out ds ∧ (isLiteral e → out.1 = g.2)

def Expected (heads : Heads) (e : Expr) (spec : Spec) :=
  ∀ q i, Input heads q → i < q.store.size →
    Describes variableRead q (against q i) (expected (spec q.path)) (expression e (some i) q)

def Seeds (heads : Heads) (e : Expr) (spec : Spec) :=
  ∀ q i, Input heads q → i < q.store.size →
    Describes variableRead q (against q i) (given e (spec q.path)) (expressionCore e (some i) q)

theorem Input.capturesType (ctx : Input heads q) (hi : i < q.store.size) : Captures q.store.size (against q i) :=
  (basis heads.procedure).captureType ctx.base hi

theorem Moves.against (h : Moves q z cs) : Bodies.against z i = Bodies.against q i := by
  funext σ; simp [Bodies.against,h.world]

private theorem join_type (seed : Seeds heads e spec_) (ctx : Input heads q) (hi : i < q.store.size) :
    Describes variableRead q (against q i) (expected (spec_ q.path))
      ((expressionCore e (some i) >>= joinExpected e i) q) := by
  let endRule : Rule ((World × Ty) × Ty) Ty := fun g => Joined (g.2,g.1.2)
  have typed := seed q i ctx hi
  have end_ (v z cs hs) (s : Issued variableRead q (against q i) (given e (spec_ q.path)) v z cs hs) :
      Defines variableRead z (extended (against q i) variableRead v) endRule (joinExpected e i v z) :=
    (finish_matches s.move.ready (Nat.lt_of_lt_of_le hi s.move.size) s.bound).congr (fun _ _ _ => Iff.rfl)
  have run := Describes.follow (ctx.capturesType hi) typed end_
  apply run.congr
  intro σ ⟨ty,hs⟩ ds
  simp [follow,given,expected,endRule,Joined,Rule.guarded,equalTypes,Rule.value,and_assoc]
  constructor
  · rintro ⟨_,_,src,_,eq,rfl,rfl⟩
    exact ⟨src,eq⟩
  · rintro ⟨src,eq⟩
    exact ⟨ty,ds,src,fun _ => eq,eq,rfl,rfl⟩

theorem Seeds.checked (seed : Seeds heads e spec_) : Expected heads e spec_ := by
  intro q i ctx hi
  obtain ⟨z,step,model,_,eq⟩ := enter_value ctx.ready e i
  rw [eq]
  have r := join_type seed (ctx.after (erased step)) (Nat.lt_of_lt_of_le hi step.size)
  rw [(erased step).against,step.same.path] at r
  exact r.enter step model

def ascribed (spec : Policy γ Ty) (ty : Ty) : Policy γ Ty :=
  fun g out ds => spec g out ds ∧ out.1 = ty

theorem Expected.ascribed (use : Expected heads e spec_) (ctx : Input heads q) (ok : Ordinary q.env ty) :
    Describes variableRead q (world q) (Conversions.ascribed (spec_ q.path) ty) (expectType e ty q) := by
  have init := fresh_defines (ctx := world q) (want := some ty) ctx.ready (by simpa using ok)
  have next (v z cs) (s : Generated variableRead q (world q) (Rule.anchor (some ty)) v z cs) :
      Describes variableRead z (extended (world q) variableRead v) (expected (spec_ q.path)) (expression e (some v) z) := by
    have r := use z v (ctx.after (erased s.state)) s.result
    rw [(erased s.state).against,s.state.same.path] at r
    exact r
  have h := begin_ (next := fun v => expression e (some v)) ctx.captures init next
  exact h.congr (by simp [proceed,Rule.anchor,expected,Conversions.ascribed,and_assoc,eq_comm])

structure Reads (heads : Heads) (e : Expr) : Prop where
  free : Free heads (expression e none) (spec heads.target e)
  seed : Seeds heads e (spec heads.target e)

theorem Reads.checked (h : Reads heads e) : Expected heads e (spec heads.target e) := h.seed.checked

theorem separate (term : Free heads (expression e none) (spec heads.target e)) (no : isLiteral e = false)
    (eq : ∀ i, expressionCore e (some i) = expressionCore e none) : Reads heads e := by
  refine ⟨term,?_⟩
  intro q i ctx _
  rw [eq,←expression_none]
  exact (term q ctx).congr (by simp [given,against,no])

end ViveProofs.Inference.Bodies.Conversions
