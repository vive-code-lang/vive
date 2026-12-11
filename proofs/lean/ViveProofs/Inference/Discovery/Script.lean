-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Bindings

/-! Discovery visits both sides of a conditional and the body of a
    loop. Nested blocks begin with the enclosing bindings. Their uses
    contribute equations even when execution cannot reach them. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

mutual
  inductive Step (lang : Language) (hs : Contracts) (result : Ty) : Names → Stmt → Names → Prop where
    | bind (init : Value hs Γ e ty) (exactType : FromAnchor (annotation lang ann) ty) :
        Step lang hs result Γ (.bind t ann e) (bindName Γ t.text ty)
    | capture (init : Value hs Γ e ty) : Step lang hs result Γ (.capture t e) (bindName Γ t.text ty)
    | ret (returns : Value hs Γ e result) : Step lang hs result Γ (.ret s (some e)) Γ
    | bare : Step lang hs result Γ (.ret s none) Γ
    | transfer : Step lang hs result Γ (.transfer t) Γ
    | branch (test : Value hs Γ e boolTy)
        (left : Block lang hs result Γ yes.toList Δ) (right : Block lang hs result Γ no.toList Ξ) :
        Step lang hs result Γ (.branch e yes no) Γ
    | loop (test : Value hs Γ e boolTy) (repeated : Block lang hs result Γ body.toList Δ) :
        Step lang hs result Γ (.loop e body) Γ
    | count (limit : Value hs Γ e ty) (repeated : Block lang hs result (bindName Γ t.text ty) body.toList Δ) :
        Step lang hs result Γ (.count t e body) Γ
    | nested (inside : Block lang hs result Γ body.toList Δ) : Step lang hs result Γ (.taskScope t body) Γ

  inductive Block (lang : Language) (hs : Contracts) (result : Ty) : Names → List Stmt → Names → Prop where
    | nil : Block lang hs result Γ [] Γ
    | cons (step : Step lang hs result Γ st Δ) (tail : Block lang hs result Δ rest Ξ) :
        Block lang hs result Γ (st :: rest) Ξ
end

/-- Names are checked against lexical scope. A condition or loop can
    constrain an enclosing formal without exporting its local aliases. -/
inductive Script (lang : Language) : List String → List Stmt → List String → Prop where
  | nil : Script lang keys [] keys
  | bind (e : Static lang keys x) (tail : Script lang (t.text :: keys) rest last) :
      Script lang keys (.bind t ann x :: rest) last
  | capture (e : Static lang keys x) (tail : Script lang (t.text :: keys) rest last) :
      Script lang keys (.capture t x :: rest) last
  | ret (e : Static lang keys x) (tail : Script lang keys rest last) :
      Script lang keys (.ret s (some x) :: rest) last
  | bare (tail : Script lang keys rest last) : Script lang keys (.ret s none :: rest) last
  | transfer (tail : Script lang keys rest last) : Script lang keys (.transfer t :: rest) last
  | branch (e : Static lang keys x) (left : Script lang keys yes.toList l) (right : Script lang keys no.toList r)
      (tail : Script lang keys rest last) : Script lang keys (.branch x yes no :: rest) last
  | loop (e : Static lang keys x) (nested : Script lang keys body.toList inner)
      (tail : Script lang keys rest last) : Script lang keys (.loop x body :: rest) last
  | count (e : Static lang keys x) (nested : Script lang (t.text :: keys) body.toList inner)
      (tail : Script lang keys rest last) : Script lang keys (.count t x body :: rest) last
  | taskScope (nested : Script lang keys body.toList inner) (tail : Script lang keys rest last) :
      Script lang keys (.taskScope t body :: rest) last

def next (out : Var) (st : Stmt) : Discover old Unit :=
  scanStatement st out (fun body _ => scan body out)

theorem scan_sequence (stmts : Array Stmt) (out : Var) :
    scan (old := old) stmts out = Traversal.sequence (next out) stmts.toList := by
  rw [scan.eq_1, ← Traversal.forIn_sequence]
  rw [forIn'_eq_forIn stmts _ _ (fun st (_ : Unit) => do next out st; pure (ForInStep.yield ())) (by intros; rfl)]

def ListRule (lang : Language) (out : Var) (stmts : List Stmt) (σ : Assignment) (Γ Δ : Names) :=
  Block lang (Contract lang σ) (σ out) Γ stmts Δ

def StepRule (lang : Language) (out : Var) (st : Stmt) (σ : Assignment) (Γ Δ : Names) :=
  Step lang (Contract lang σ) (σ out) Γ st Δ

theorem Inputs.block_stable (ins : Inputs lang keys q) (slot : i < width q) (stmts : List Stmt) :
    Captures (width q) (ListRule lang i stmts) := by
  intro σ τ agree
  unfold ListRule
  rw [ins.headers.contracts _ _ agree, agree _ slot]

def Runs (lang : Language) (keys last : List String) (out : Var)
    (act : Discover old Unit) (rule : Assignment → Names → Names → Prop) :=
  ∀ (q : Snapshot old), Inputs lang keys q → out < width q →
    Yields lang last q (act q).2 (fun σ => rule σ (named q σ))

def RunsList (lang : Language) (keys last : List String) (out : Var) (stmts : List Stmt) :=
  ∀ {old}, Runs (old := old) lang keys last out (Traversal.sequence (next out) stmts) (ListRule lang out stmts)

def RunsStep (lang : Language) (keys last : List String) (out : Var) (st : Stmt) :=
  ∀ {old}, Runs (old := old) lang keys last out (next out st) (StepRule lang out st)

theorem RunsList.block {sts : Array Stmt} (h : RunsList lang keys last out sts.toList) :
    Runs (old := old) lang keys last out (scan sts out) (ListRule lang out sts.toList) := by
  rw [scan_sequence]
  exact h

theorem RunsStep.cons (h : RunsStep lang keys mid out st) (k : RunsList lang mid last out rest) :
    RunsList lang keys last out (st :: rest) := by
  intro old q ins slot
  have one := h q ins slot
  have two := k _ one.inputs (Nat.lt_of_lt_of_le slot one.grows.size)
  exact (one.then two (ins.block_stable slot rest)).congr (by
    intro σ Δ
    constructor
    · exact fun ⟨_, step, tail⟩ => Block.cons step tail
    · intro yes
      cases yes with | cons a b => exact ⟨_, a, b⟩)

theorem empty_list : RunsList lang keys keys out [] := by
  intro old q ins _
  have h := (Establishes.trivial ins.bounded).keeps ins rfl
  exact h.congr (by
    intro σ Δ
    constructor
    · exact fun ⟨_, e⟩ => e ▸ Block.nil
    · intro yes
      cases yes
      exact ⟨True.intro, rfl⟩)

theorem runs_bind (e : Generates lang keys x) :
    RunsStep lang keys (t.text :: keys) out (.bind t ann x) := by
  intro old q ins _
  exact ((e.initializer ins ann).introduce ins t).congr (by
    intro σ Δ
    constructor
    · exact fun ⟨_, ⟨val, ty⟩, eq⟩ => eq.symm ▸ Step.bind val ty
    · intro yes
      cases yes with | bind val ty => exact ⟨_, ⟨val, ty⟩, rfl⟩)

theorem runs_capture (e : Generates lang keys x) :
    RunsStep lang keys (t.text :: keys) out (.capture t x) := by
  intro old q ins _
  exact ((e.initializer ins none).introduce ins t).congr (by
    intro σ Δ
    constructor
    · exact fun ⟨_, ⟨val, _⟩, eq⟩ => eq.symm ▸ Step.capture val
    · intro yes
      cases yes with | capture val => exact ⟨_, ⟨val, by simp [FromAnchor, annotation]⟩, rfl⟩)

/-- An unresolved result cannot choose between an ordinary declaration
    and a tag. The scan observes the shared slot and leaves it open. -/
theorem returned_tag_waits {q : Snapshot old} (unknown : (observe out q).1 = none)
    (tag : q.tags.contains name.tagName = true) :
    (next out (.ret s (some (.call name args))) q).2 = (allocate none (observe out q).2).2 := by
  have knownTag : (observe out q).2.tags.contains name.tagName = true := tag
  change (probe (.call name args) (some out) true q).2 = _
  simp only [probe.eq_4, state_bind, state_get, state_pure, unknown, knownTag, Option.isNone_none, Bool.true_and, ↓reduceIte]

theorem runs_return (e : Generates lang keys x) :
    RunsStep lang keys keys out (.ret s (some x)) := by
  intro old q ins slot
  obtain ⟨h, scope⟩ := e.expected ins slot true
  exact (h.keeps ins scope).congr (by
    intro σ Δ
    constructor
    · exact fun ⟨val, eq⟩ => eq ▸ Step.ret val
    · intro yes
      cases yes with | ret val => exact ⟨val, rfl⟩)

theorem runs_bare : RunsStep lang keys keys out (.ret s none) := by
  intro old q ins _
  exact ((Establishes.trivial ins.bounded).keeps ins rfl).congr (by
    intro σ Δ
    constructor
    · exact fun ⟨_, eq⟩ => eq ▸ Step.bare
    · intro yes
      cases yes
      exact ⟨True.intro, rfl⟩)

theorem runs_transfer : RunsStep lang keys keys out (.transfer t) := by
  intro old q ins _
  exact ((Establishes.trivial ins.bounded).keeps ins rfl).congr (by
    intro σ Δ
    constructor
    · exact fun ⟨_, eq⟩ => eq ▸ Step.transfer
    · intro yes
      cases yes
      exact ⟨True.intro, rfl⟩)

end ViveProofs.Inference.Discovery
