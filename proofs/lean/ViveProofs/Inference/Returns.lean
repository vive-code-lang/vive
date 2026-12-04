-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Statements
import ViveProofs.Inference.Context

/-! A value-returning statement supplies its result contract to expression
    inference and records the expression for later constant checking. -/

namespace ViveProofs.Inference

open Vive.Surface Vive.Surface.Elaboration Unification

def returning (e : Expr) (site : Site) : Solve Bool := do
  stored e
  settled site
  return true

theorem discard_then (pass : Solve α) (more : Solve β) :
    (discard pass >>= fun _ => more) = (pass >>= fun _ => more) := by
  funext q
  change EStateM.bind (EStateM.map _ pass) _ q = EStateM.bind pass _ q
  simp only [EStateM.bind, EStateM.map]
  cases pass q <;> rfl

private theorem return_def (shape : ScalarTerm e) (site : Site) (top : Bool) (q : Problem) :
    statements #[.ret site (some e)] top q = (expectType e q.result >>= fun _ => returning e site) q := by
  rw [Elaboration.statements.eq_def _ top]
  simp
  cases shape <;> simp [Elaboration.statement, returning, expectType, bind_assoc, discard_then, Stmt.site] <;> rfl

private theorem return_mark (ready : Ready q) (empty : q.pending.isEmpty) :
    Defines (unchanged Bool) q ctx (Rule.value fun _ => true) (returning e site q) := by
  let z := {q with stored := q.stored.insert e.site.key}
  have done : returning e site q = .ok true z := by
    unfold returning stored settled
    dsimp only [Bind.bind, EStateM.bind, modify, modifyGet, MonadStateOf.modifyGet, EStateM.modifyGet,
      get, getThe, MonadStateOf.get, EStateM.get]
    simp only [empty, ↓reduceIte]
    rfl
  rw [done]
  exact defines_value (Change.quiet ready rfl rfl rfl) (fun _ h => h) trivial (fun _ => rfl)

def terminal (result : Ty) (typing : Rule γ Ty) : Rule γ Bool :=
  fun names done needs => done = true ∧ typing names result needs

theorem return_context {basis : Basis γ} (infer : InContext e spec basis) (start : basis.supports q)
    (result : Ordinary q.env q.result) (empty : q.pending.isEmpty) :
    Defines (unchanged Bool) q (basis.read q) (terminal q.result (spec q.path))
      ((expectType e q.result >>= fun _ => returning e site) q) := by
  have value := infer.ascribed start result
  let mark : Rule (γ × Ty) Bool := Rule.value fun _ => true
  have clear (v z cs) (out : Generated variableRead q (basis.read q) (ascribed (spec q.path) q.result) v z cs) :
      Defines (unchanged Bool) z (extended (basis.read q) variableRead v) mark (returning e site z) :=
    return_mark out.state.ready (out.state.same.pending.symm ▸ empty)
  have body := Defines.bind (next := fun _ => returning e site) (basis.captures start) value clear
  refine body.congr ?_
  intro σ done ds
  constructor
  · rintro ⟨_, _, _, ⟨typed, rfl⟩, ⟨yes, rfl⟩, rfl⟩
    exact ⟨yes, by simpa using typed⟩
  · rintro ⟨yes, typed⟩
    exact ⟨_, ds, [], ⟨typed, rfl⟩, ⟨yes, rfl⟩, by simp⟩

theorem return_generates (shape : ScalarTerm e) (ready : Ready q)
    (result : Ordinary q.env q.result) (empty : q.pending.isEmpty) :
    Defines (unchanged Bool) q (named q) (terminal q.result (Equations e q.path))
      (statements #[.ret site (some e)] top q) := by
  rw [return_def shape]
  exact return_context (scalar_context shape) ready result empty

/-- The single-return body followed by the production constraint check
    succeeds exactly when its lexical inputs and declared result determine
    every operand type required by the expression. -/
theorem return_iff (shape : ScalarTerm e) (ready : Ready q) (init : FreshBody q)
    (result : Ordinary q.env q.result) (empty : q.pending.isEmpty) :
    Returns (closeResult (statements #[.ret site (some e)] top) q) true ↔
      PrincipalType (Alternatives q (named q)) (ascribed (Equations e q.path) q.result) q.env q.result := by
  rw [(return_generates shape ready result empty).close_result init]
  simp [PrincipalType, IsPrincipal, terminal, ascribed]
  constructor
  · rintro ⟨ds, ⟨exists_, fixed⟩, permits⟩
    exact ⟨ds, ⟨exists_, fun g t us h term eq => ⟨eq, fixed g us h (eq ▸ term)⟩⟩, permits⟩
  · rintro ⟨ds, ⟨exists_, fixed⟩, permits⟩
    exact ⟨ds, ⟨exists_, fun g us h term => (fixed g _ us h term rfl).2⟩, permits⟩

end ViveProofs.Inference
