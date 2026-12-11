-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Lanes.Syntax
import Vive.Surface.Syntax.Tree

namespace Vive.Surface.Lanes

/-- The spelling `lane.add` can also be the canonical key of a member
    imported under a different alias. Only intrinsic calls receive a
    reserved key. The token retains its authored spelling and position. -/
def intrinsic (t : Token) : Token := {t with text := "$op." ++ t.text, role := .spelling t.text}

def resolve? (t : Token) (importsLane : Bool) : Option Token :=
  if !importsLane && (Core.IR.LaneOp.parse? t.text).isSome then some (intrinsic t) else none

/-- Raw source uses the ordinary spelling. Resolved instructions use
    the original spelling recorded with the reserved intrinsic key. -/
def spelling (t : Token) :=
  if t.text.front == '$' && t.text == "$op." ++ t.tagName then t.tagName else t.text

def parse? (t : Token) := Core.IR.LaneOp.parse? (spelling t)

/-- Static width is checked even for a scheme without a numeric request. -/
def validate (path : String) (t : Token) (op : Core.IR.LaneOp) (args : Array Expr) : Except String Unit := do
  let arity := if op.unary then 2 else 3
  unless args.size == arity do failAt path t.toSite "S_ARITY" s!"{spelling t} expects {arity} arguments"
  let some (.literal _ bits) := args.back? | failAt path t.toSite "S_TYPE" "expected a static lane width"
  unless [8,16,32].contains bits do failAt path t.toSite "S_TYPE" "expected a static lane width of 8, 16 or 32"

end Vive.Surface.Lanes
