-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Scan.Model

/-! Align private comparison phases with the fallback traversal.
    The observed C slots and heap stay fixed through the comparison.
    Only the sign of the library result is exposed to the worker. -/
namespace Vive.C.Views.Scan
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

inductive Phase where
  | test | bind | left | right (a : UInt8) | check (a b : UInt8)
  | order (a b : UInt8) | advance | increment | latch
  deriving Repr, DecidableEq

def Plan.enter (p : Plan) : Phase := if p.loadAfter.isSome then .bind else .left
def Plan.step (p : Plan) : Phase := if p.incAfter.isSome then .advance else .increment

structure Cursor where
  job : Job
  pos : UInt64
  phase : Phase

def Job.begin (j : Job) : Cursor := ⟨j,j.first,.test⟩

inductive Step where
  | more (c : Cursor)
  | done (sign : Ordering)

def Cursor.stage (c : Cursor) (p : Phase) := some (Step.more {c with phase := p})

def Cursor.next (c : Cursor) (m : Heap) : Option Step := do
  match c.phase with
  | .test => if c.pos < c.job.stop then c.stage c.job.plan.enter else return .done .eq
  | .bind => c.stage .left
  | .left => c.stage (.right (← c.job.left.load? m c.pos))
  | .right a => c.stage (.check a (← c.job.right.load? m c.pos))
  | .check a b =>
    if a = b then c.stage c.job.plan.step
    else if c.job.plan.edges.less = c.job.plan.edges.greater then return .done (order a b)
    else c.stage (.order a b)
  | .order a b => return .done (order a b)
  | .advance => c.stage .increment
  | .increment => return .more {c with phase := .latch,pos := c.pos+1}
  | .latch => c.stage .test

def Cursor.run (m : Heap) (fuel : Nat) (step : Step) : Option Step :=
  match fuel,step with
  | 0,_ | _,.done .. => some step
  | n+1,.more c => (c.next m).bind (run m n)

end Vive.C.Views.Scan
