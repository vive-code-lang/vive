-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Paint.Model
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

/-- Count intervening jumps. A simple path has at most as many
    labels as the worker. A cycle cannot end at a store. -/
def path (w : Worker) (body : String) : Nat → Nat × String
  | 0 => (0,body)
  | k+1 =>
    match w.fetch body with
    | some (.jump next) =>
      let tail := path w next k
      (tail.1+1,tail.2)
    | _ => (0,body)

def Job.cost (j : Job) (w : Worker) :=
  match w.fetch j.plan.fallback with
  | some (.branch _ body _) => (4+(path w body w.blocks.length).1)*j.count.toNat
  | _ => 0

def Job.finish (j : Job) (w : Worker) (s : Slots) (m : Heap) : Option Frame := do
  let out ← j.memset m
  return ⟨j.plan.exit,← j.publish w.vars s,out⟩

def Route.shape (r : Route) (p : Plan) (w : Worker) :=
  w.fetch p.fallback = some (.branch p.condition r.body p.exit) ∧
  w.fetch (path w r.body w.blocks.length).2 = some (.byte (p.guard_ r) (p.transfer r)) ∧
  w.fetch r.increment = some (.assign p.index (bump p.index) r.latch) ∧
  w.fetch r.latch = some (.jump p.fallback)

instance : Decidable (Route.shape r p w) := by unfold Route.shape; infer_instance

def route? (p : Plan) (w : Worker) : Option {r : Route // r.shape p w} := do
  let .branch _ body _ ← w.fetch p.fallback | none
  let .byte _ t ← w.fetch (path w body w.blocks.length).2 | none
  let .assign _ _ latch ← w.fetch t.success | none
  let r : Route := ⟨body,t.success,latch,t.checks.bounds == .checked,t.checks.size,t.failure⟩
  if ok : r.shape p w then return ⟨r,ok⟩
  none

end Vive.C.Views.Paint
