-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Elaboration.Application
import ViveProofs.Inference.Persistence.Solver

/-! A call adds constraints for its actual arguments and selected head.
    It can refine a previously open type in the prepared table. -/

namespace ViveProofs.Inference.Persistence

open Vive.Surface Vive.Surface.Elaboration
open Unification

open Vive.Surface.Elaboration.Calls
open ViveProofs.Effects.Generation (Relates)

@[infer_steps] theorem viewArgument_keeps (s a b) : Preserving (viewArgument s a b) := by
  unfold viewArgument
  retains_types

@[infer_steps] theorem checkValue_keeps (arg ty mode) : Preserving (checkValue arg ty mode) := by
  unfold checkValue
  retains_types

@[infer_steps] theorem reserve_keeps (call arg roots ty) : Preserving (reserve call arg roots ty) := by
  unfold reserve
  retains_types

theorem argument_keeps (a p m) (value place : Solve Var)
    (v : Preserving value) (q : Preserving place) :
    Preserving (argument a p m value place) := by
  unfold argument
  retains_types

@[infer_steps] theorem slot_keeps (v ty) : Preserving (slot @fresh v ty) := by
  unfold slot
  retains_types

private theorem context_ok (expected : Option Var) (next : Option Ty → Solve α)
    (ok : ∀ ctx, Preserving (next ctx)) :
    Preserving (match expected with
      | some v => typeOf v >>= next
      | none => pure none >>= next) := by
  cases expected with
  | some v => exact Relates.bind (typeOf_keeps v) ok
  | none => exact ok none

/-- The binder’s numeric requirement precedes evaluation of the
    arguments. Their own requests keep that requirement available
    when the enclosing call publishes its request. -/
private theorem request_keeps (t : Token) (caller path : String) (i : Var) (args : Solve α) (rest : Solve β)
    (actuals : Preserving args) (tail : Preserving rest) :
    Preserving (do
      require (.numeric t.toSite i)
      let _ ← args
      modify fun q => posted q ⟨t, caller, path, t.toSite, i⟩
      rest) := by
  constructor
  intro q x z read
  let r : TemplateCall := ⟨t, caller, path, t.toSite, i⟩
  obtain ⟨_, a, add, read⟩ := (ViveProofs.Parser.reads_bind ..).mp read
  have first := (require_keeps _).building add
  have used : Required a r := by cases add; exact required q r
  obtain ⟨_, b, inner, read⟩ := (ViveProofs.Parser.reads_bind ..).mp read
  have next := actuals.building inner
  have needed := used.grow next.carries
  obtain ⟨_, c, report, read⟩ := (ViveProofs.Parser.reads_bind ..).mp read
  have recorded : Building b c := by cases report; exact ⟨⟨.refl _, rfl, rfl, .posted needed⟩,rfl⟩
  exact (first.then next).then (recorded.then (tail.building read))

theorem generate_keeps (t : Token) (args : Array Expr) (expected : Option Var)
    (value : (a : Expr) → a ∈ args → Option Var → Solve Var)
    (place : (a : Expr) → a ∈ args → Solve Var)
    (v : ∀ a mem ctx, Preserving (value a mem ctx))
    (p : ∀ a mem, Preserving (place a mem)) :
    Preserving (generate t args expected value place) := by
  unfold generate procedure
  simp only [bind_pure]
  apply Relates.bind Relates.get
  intro q
  apply context_ok expected
  intro ctx
  let scope : Calls.Scope := ⟨q.env,q.binder?,q.templates,q.signatures⟩
  generalize (scope.select ctx t).val = found
  cases found
  case template =>
    repeat' first
      | with_reducible apply argument_keeps
      | apply request_keeps t q.functionName q.path
      | retain_step
  all_goals repeat' first | with_reducible apply argument_keeps | retain_step

end ViveProofs.Inference.Persistence
