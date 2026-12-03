-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Discovery.Script

/-! The private-input scan of a conditional, loop and counted loop
    conjoins the equations of its lexical blocks. A counted index has
    the type of the limit for the duration of its block. -/

namespace ViveProofs.Inference.Discovery

open Vive.Surface Vive.Surface.Elaboration
open Unification PrivateInputs

abbrev ScopeRule := Assignment → Names → Names → Prop

def scopedRule (rule : ScopeRule) : ScopeRule := fun σ Γ Δ => (∃ inner, rule σ Γ inner) ∧ Γ = Δ

def followed (left right : ScopeRule) : ScopeRule :=
  fun σ Γ Δ => ∃ mid, left σ Γ mid ∧ right σ mid Δ

theorem Runs.congr (h : Runs lang keys last out action first)
    (same : ∀ σ Γ Δ, first σ Γ Δ ↔ second σ Γ Δ) : Runs lang keys last out action second :=
  fun _q ins bound => (h _q ins bound).congr (fun σ Δ => same σ _ Δ)

theorem Runs.then (h : Runs lang keys mid out a left) (k : Runs lang mid last out b right)
    (stable : ∀ {q : Data}, Inputs lang keys q → out < width q → Captures (width q) right) :
    Runs lang keys last out (a >>= fun _ => b) (followed left right) := by
  intro q ins slot
  have one := h q ins slot
  exact one.then (k _ one.inputs (Nat.lt_of_lt_of_le slot one.grows.size)) (stable ins slot)

theorem Runs.scoped (h : Runs lang keys last out action rule) :
    Runs lang keys keys out (PrivateInputs.scope action) (scopedRule rule) :=
  fun q ins slot => ((h q ins slot).discard.restore q.locals).keeps ins rfl

theorem Inputs.scoped_stable {body : Array Stmt} (h : Inputs lang keys q) (slot : i < width q) :
    Captures (width q) (scopedRule (ListRule lang i body.toList)) := by
  intro σ τ same
  unfold scopedRule
  rw [h.block_stable slot _ _ _ same]

def condition (x : Expr) : Discover old Unit := do
  discard <| probe x (some (← allocate (some boolTy)))

def tests (lang : Language) (x : Expr) : ScopeRule :=
  fun σ Γ Δ => Value (Contract lang σ) Γ x boolTy ∧ Γ = Δ

theorem Generates.tests (h : Generates lang keys x) :
    Runs (old := old) lang keys keys out (condition x) (Discovery.tests lang x) := by
  intro q ins _
  have test := h.freshRead ins (some boolTy) false
  exact (test.discard.keeps ins test.locals).congr (by simp [Discovery.tests, wanted, FromAnchor])

theorem runs_branch {yes no : Array Stmt} (test : Generates lang keys x)
    (left : RunsList lang keys l out yes.toList) (right : RunsList lang keys r out no.toList) :
    RunsStep lang keys keys out (.branch x yes no) := by
  intro old
  have l := test.tests.then (left.block (old := old)).scoped Inputs.scoped_stable
  exact (l.then right.block.scoped Inputs.scoped_stable).congr (by
    intro σ Γ Δ
    constructor
    · rintro ⟨_, ⟨_, ⟨cond, rfl⟩, ⟨_, first⟩, rfl⟩, ⟨_, second⟩, rfl⟩
      exact Step.branch cond first second
    · intro done_
      cases done_ with
      | branch cond first second =>
        exact ⟨_, ⟨_, ⟨cond, rfl⟩, ⟨_, first⟩, rfl⟩, ⟨_, second⟩, rfl⟩)

theorem runs_loop {body : Array Stmt} (test : Generates lang keys x)
    (repeat_ : RunsList lang keys inner out body.toList) : RunsStep lang keys keys out (.loop x body) := by
  intro old
  exact (test.tests.then (repeat_.block (old := old)).scoped Inputs.scoped_stable).congr (by
    intro σ Γ Δ
    constructor
    · rintro ⟨_, ⟨cond, rfl⟩, ⟨_, inside⟩, rfl⟩
      exact Step.loop cond inside
    · intro done_
      cases done_ with | loop cond inside => exact ⟨_, ⟨cond, rfl⟩, ⟨_, inside⟩, rfl⟩)

theorem runs_nested {body : Array Stmt} (inside : RunsList lang keys last out body.toList) :
    RunsStep lang keys keys out (.taskScope t body) := by
  intro old
  exact (inside.block (old := old)).scoped.congr (by
    intro σ Γ Δ
    constructor
    · rintro ⟨⟨_, h⟩, rfl⟩
      exact Step.nested h
    · intro done_
      cases done_ with | nested h => exact ⟨⟨_, h⟩, rfl⟩)

theorem runs_count {body : Array Stmt} (limit : Generates lang keys x)
    (inside : RunsList lang (t.text :: keys) last out body.toList) : RunsStep lang keys keys out (.count t x body) := by
  intro old q ins slot
  let init := probe x none false q
  have loc : init.2.locals = q.locals := (limit.initializer ins none).locals
  let inner := (scan body out (introduce init.2 t init.1)).2
  have entry := runs_capture (t := t) limit q ins slot
  have content := inside.block _ entry.inputs (Nat.lt_of_lt_of_le slot entry.grows.size)
  have block := entry.then content (ins.block_stable slot body.toList)
  change Yields _ _ q {inner with locals := init.2.locals} _
  rw [loc]
  exact ((block.discard.restore q.locals).keeps ins rfl).congr (by
    intro σ Γ
    constructor
    · rintro ⟨⟨_, _, mark, ok⟩, rfl⟩
      cases mark with | capture val => exact Step.count val ok
    · intro done_
      cases done_ with | count val ok => exact ⟨⟨_, _, Step.capture val, ok⟩, rfl⟩)

theorem script_generates (script : Script lang keys sts last) (out : Var) :
    RunsList lang keys last out sts := by
  induction script with
  | nil => exact empty_list
  | bind expr _ ih => exact RunsStep.cons (runs_bind (generates expr)) ih
  | capture expr _ ih => exact RunsStep.cons (runs_capture (generates expr)) ih
  | ret expr _ ih => exact RunsStep.cons (runs_return (generates expr)) ih
  | bare _ ih => exact RunsStep.cons runs_bare ih
  | transfer _ ih => exact RunsStep.cons runs_transfer ih
  | branch expr _ _ _ yes no ih => exact RunsStep.cons (runs_branch (generates expr) yes no) ih
  | loop expr _ _ body ih => exact RunsStep.cons (runs_loop (generates expr) body) ih
  | count expr _ _ body ih => exact RunsStep.cons (runs_count (generates expr) body) ih
  | taskScope _ _ body ih => exact RunsStep.cons (runs_nested body) ih

end ViveProofs.Inference.Discovery
