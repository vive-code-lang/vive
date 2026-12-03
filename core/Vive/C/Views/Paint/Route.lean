-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Paint.Cursor
import Vive.C.Views.Worker.Blocks

/-! Recover the labels of the scalar fallback. Validate that its
    comparison, transfer, increment and backedge use the same
    operands and exit as the fill. Its transfer may have either
    or both checks independently elided. -/
namespace Vive.C.Views.Paint
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

structure Route where
  body : String
  increment : String
  latch : String
  span : Bool
  width : Bool
  refusal : Option String

def Plan.condition (t : Plan) := Expr.binary .lt (operand t.index) t.limit

def Plan.inView (t : Plan) := Expr.binary .lt (operand t.index) (extent t.view)

def Plan.guard_ (t : Plan) (r : Route) : Option Expr :=
  match r.span,r.width with
  | true,true => some (.andAlso t.inView (fitsByte t.color))
  | true,false => some t.inView
  | false,true => some (fitsByte t.color)
  | false,false => none

def Plan.transfer (t : Plan) (r : Route) : Transfer :=
  ⟨⟨t.view,operand t.index,.store t.color⟩,⟨if r.span then .checked else .omitted,r.width⟩,r.increment,r.refusal⟩

def Route.label (r : Route) (t : Plan) : Phase → String
  | .test => t.fallback
  | .store => r.body
  | .increment => r.increment
  | .latch => r.latch

def Route.row (r : Route) (t : Plan) : Phase → Counted.Statement
  | .test => .branch t.condition r.body t.exit
  | .store => .byte (t.guard_ r) (t.transfer r)
  | .increment => .assign t.index (bump t.index) r.latch
  | .latch => .jump t.fallback

def Route.shape (r : Route) (t : Plan) (w : Worker) := ∀ phase, w.fetch (r.label t phase) = some (r.row t phase).block

private def propose (p : Plan) (w : Worker) : Option Route := do
  let .branch _ body _ ← w.fetch p.fallback | none
  let .byte _ t ← w.fetch body | none
  let .assign _ _ latch ← w.fetch t.success | none
  return ⟨body,t.success,latch,t.checks.bounds == .checked,t.checks.size,t.failure⟩

def route? (p : Plan) (w : Worker) : Option {r : Route // r.shape p w} := do
  let r ← propose p w
  if ok : ∀ phase ∈ [Phase.test,.store,.increment,.latch], w.fetch (r.label p phase) = some (r.row p phase).block then
    return ⟨r,fun phase => ok phase (by cases phase <;> simp)⟩
  none

end Vive.C.Views.Paint
