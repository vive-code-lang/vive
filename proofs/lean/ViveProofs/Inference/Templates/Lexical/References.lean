-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Templates
import ViveProofs.Surface.Rewrite.Arrays

/-! The scheme dependency reader visits every admissible scalar
    statement and expression. A head is observed before its arguments
    unless it spells the binder. Both branches and all match arms
    contribute their references in lexical order. -/

namespace ViveProofs.Inference.Templates.Lexical

open Vive.Surface Vive.Surface.Elaboration

abbrev Tokens := Array Token
abbrev Arm := Token × Array Token × Token × Expr
def value (arm : Arm) := arm.2.2.2

def mention (binder : String) (name : Token) (prior : Tokens) :=
  if name.text = binder then prior else prior.push name

theorem bound_read (path : String) (field : Token) (valid : Bool) (x z : α) :
    Elaboration.Templates.boundRead path field valid x = .ok z ↔ valid ∧ x = z := by
  cases valid <;> simp [Elaboration.Templates.boundRead,failAt]

mutual
  inductive Term (b : String) : Tokens → Expr → Tokens → Prop where
    | literal : Term b r (.literal s n) r
    | boolean : Term b r (.boolean s v) r
    | name : Term b r (.name token) r
    | unary (arg : Term b r x z) : Term b r (.unary op x) z
    | binary (lhs : Term b r x s) (rhs : Term b s y z) : Term b r (.binary op x y) z
    | call (args : Terms b (mention b n r) xs.toList z) : Term b r (.call n xs) z
    | matchValue (scrut : Term b r x s) (each : Terms b s (arms.toList.map value) z) :
        Term b r (.matchValue t x arms) z
    | bound (head : (endpointHead? x n).isSome) : Term b r (.field x n) r

  inductive Terms (b : String) : Tokens → List Expr → Tokens → Prop where
    | nil : Terms b r [] r
    | cons (one : Term b r x s) (more : Terms b s xs z) : Terms b r (x::xs) z
end

mutual
  inductive Step (b : String) : Tokens → Stmt → Tokens → Prop where
    | bind (term : Term b r e z) : Step b r (.bind name ty e) z
    | assign (term : Term b r e z) : Step b r (.assign name e) z
    | ret (term : Term b r e z) : Step b r (.ret site (some e)) z
    | branch (cond : Term b r e s) (pos : Body b s yes.toList t) (neg : Body b t no.toList z) :
        Step b r (.branch e yes no) z
    | loop (cond : Term b r e s) (body : Body b s xs.toList z) : Step b r (.loop e xs) z
    | count (bound : Term b r e s) (body : Body b s xs.toList z) : Step b r (.count n e xs) z
    | transfer : Step b r (.transfer n) r

  inductive Body (b : String) : Tokens → List Stmt → Tokens → Prop where
    | nil : Body b r [] r
    | cons (one : Step b r x s) (more : Body b s xs z) : Body b r (x::xs) z
end

structure Series (one : σ → α → σ → Prop) (many : σ → List α → σ → Prop) : Prop where
  nil : ∀ x z, many x [] z ↔ x = z
  cons : ∀ x a xs z, many x (a::xs) z ↔ ∃ y, one x a y ∧ many y xs z

local macro "series" : tactic => `(tactic| (
  constructor
  · intro x z
    constructor
    · intro h; cases h; rfl
    · intro eq; cases eq; constructor
  · intro x a xs z
    constructor
    · intro h; cases h; exact ⟨_,by assumption, by assumption⟩
    · rintro ⟨u, h, k⟩; exact .cons h k))

theorem terms (b : String) : Series (Term b) (Terms b) := by series
theorem body (b : String) : Series (Step b) (Body b) := by series

theorem Series.fold {f : σ → β → Except String σ} {map : β → α} {xs : Array β} (h : Series one many)
    (item : ∀ r a, a ∈ xs → ∀ z, f r a = .ok z ↔ one r (map a) z) (r z : σ) :
    xs.foldlM f r = .ok z ↔ many r (xs.toList.map map) z := by
  have seq (ys : List β) (r : σ) (subset : ∀ a ∈ ys, a ∈ xs) :
      ys.foldlM f r = .ok z ↔ many r (ys.map map) z := by
    induction ys generalizing r with
    | nil => simp [h.nil, ViveProofs.Surface.Rewrite.pure_ok]
    | cons y ys ih =>
      have first := item r y (subset _ (.head _))
      have more (s) := ih s fun a mem => subset a (.tail _ mem)
      simp only [List.foldlM_cons, ViveProofs.Surface.Rewrite.bind_ok, List.map_cons, h.cons, first, more]
  simpa using seq xs.toList r (by simp)

theorem Series.array {f : σ → α → Except String σ} {xs : Array α} (h : Series one many)
    (item : ∀ r a, a ∈ xs → ∀ z, f r a = .ok z ↔ one r a z) (r z : σ) :
    xs.foldlM f r = .ok z ↔ many r xs.toList z := by
  simpa using h.fold (map := id) item r z

end ViveProofs.Inference.Templates.Lexical
