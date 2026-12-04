-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Inference.Origins.Binding
import ViveProofs.Inference.Origins.Expression
import Vive.Surface.Elaboration.Application

/-! Calls record the lexical origins supplied by their argument and place readers. -/
namespace ViveProofs.Inference.Origins

open Vive.Surface Vive.Surface.Elaboration
open ViveProofs.Parser (Reads reads_bind)
open ViveProofs.Effects.Generation (Relates)

open Vive.Surface.Elaboration.Calls Unification

@[lexical_origin_steps] theorem viewArgument_ok (s a b) : Checks r bs (viewArgument s a b) := by
  unfold viewArgument
  keeps_origins

@[lexical_origin_steps] theorem checkValue_ok (a t mode) (refs : All r bs a) : Checks r bs (checkValue a t mode) := by
  unfold checkValue
  keeps_origins
  exact lookup_at refs.name

@[lexical_origin_steps] theorem reserve_ok (call arg roots ty) : Checks r bs (reserve call arg roots ty) := by
  unfold reserve
  keeps_origins

@[lexical_origin_steps] theorem slot_ok (v ty) : Checks r bs (slot @fresh v ty) := by
  unfold slot
  keeps_origins

private theorem argument_ok (a p m) (refs : All r bs a) (value place : Solve Var) (v : Checks r bs value) (pl : Checks r bs place) :
    Checks r bs (argument a p m value place) := by
  unfold argument
  keeps_origins
  exact lookup_at refs.name

private theorem context_ok (expected : Option Var) (next : Option Ty → Solve α) (ok : ∀ ctx, Checks r bs (next ctx)) :
    Checks r bs (match expected with
      | some v => typeOf v >>= next
      | none => pure none >>= next) := by
  cases expected with
  | some v => exact Relates.bind (type_ok v) ok
  | none => exact ok none

theorem call_ok (t : Token) (args : Array Expr) (expected : Option Var)
    (value : (a : Expr) → a ∈ args → Option Var → Solve Var)
    (place : (a : Expr) → a ∈ args → Solve Var)
    (refs : ∀ a ∈ args, All r bs a)
    (v : ∀ a mem ctx, Checks r bs (value a mem ctx))
    (p : ∀ a mem, Checks r bs (place a mem)) : Checks r bs (generate t args expected value place) := by
  unfold generate procedure
  simp only [bind_pure]
  apply Relates.bind Relates.get
  intro q
  apply context_ok expected
  intro ctx
  let scope : Calls.Scope := ⟨q.env,q.binder?,q.templates,q.signatures⟩
  generalize (scope.select ctx t).val = found
  cases found <;> repeat' first | with_reducible apply argument_ok | (solve | apply refs; assumption) | origin_step

end ViveProofs.Inference.Origins
