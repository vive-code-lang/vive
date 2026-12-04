-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Paint.Model

/-! Model the bulk operation with a private cursor. Its phases align
    observations with the ordinary traversal's test, byte store,
    counter advance and backedge. The worker's slots are published
    only after the last write has completed. -/
namespace Vive.C.Views.Paint
open Scalar (Expr Place Tokens)
open Counted (operand constant bump)

inductive Phase where
  | test | store | increment | latch
  deriving DecidableEq, Repr

structure Cursor where
  job : Job
  pos : UInt64
  phase : Phase

def Job.begin (j : Job) : Cursor := ⟨j,j.start,.test⟩

inductive Step where
  | more (c : Cursor) (m : Heap)
  | done (label : String) (s : Slots) (m : Heap)

def Cursor.next (c : Cursor) (vars : Vars) (s : Slots) (m : Heap) : Option Step := do
  match c.phase with
  | .test =>
    if c.pos = c.job.stop then return .done c.job.plan.exit (← c.job.publish vars s) m
    return .more {c with phase := .store} m
  | .store => return .more {c with phase := .increment} (← c.job.write m c.pos)
  | .increment => return .more {c with phase := .latch,pos := c.pos+1} m
  | .latch => return .more {c with phase := .test} m

def Cursor.run (vars : Vars) (s : Slots) (fuel : Nat) (step : Step) : Option Step :=
  match fuel,step with
  | 0,_ | _,.done .. => some step
  | next+1,.more c m => (c.next vars s m).bind (run vars s next)

end Vive.C.Views.Paint
