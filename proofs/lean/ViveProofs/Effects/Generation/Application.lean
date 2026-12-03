-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Application
import ViveProofs.Effects.Generation.Solver

namespace ViveProofs.Effects.Generation

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)

open Vive.Surface.Elaboration.Calls

@[effect_steps] theorem viewArgument_records (s a b) : Records False (viewArgument s a b) := by
  unfold viewArgument
  preserves_scopes

theorem argument_records (a p m) (value place : Solve Var)
    (v : Records False value) (q : Records False place) :
    Records False (argument a p m value place) := by
  unfold argument
  preserves_scopes

@[effect_steps] theorem slot_records (v ty) : Records False (slot @fresh v ty) := by
  unfold slot
  preserves_scopes

@[effect_steps] theorem template_records (req : TemplateCall) (t : Token) (v : Var) (ty : Option Ty) :
    Records False (do
      modify fun st => {st with templateCalls := st.templateCalls.push req, calls := st.calls.insert t.text}
      let result ← slot @fresh v ty
      note t.toSite result (some (.procedure t.text))) :=
  procedure_records (slot_records v ty)
    (fun q => {q with templateCalls := q.templateCalls.push req, calls := q.calls.insert t.text})
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-- An application records its procedure edge together with its typed site.
    Each nested actual may contribute its own edges. -/
theorem generate_records (t : Token) (args : Array Expr) (expected : Option Var)
    (value : (a : Expr) → a ∈ args → Option Var → Solve Var)
    (place : (a : Expr) → a ∈ args → Solve Var)
    (v : ∀ a mem ctx, Records False (value a mem ctx))
    (p : ∀ a mem, Records False (place a mem)) :
    Records False (generate t args expected value place) := by
  unfold generate
  simp only [bind_pure]
  repeat' first
    | with_reducible apply argument_records
    | scope_step

end ViveProofs.Effects.Generation
