-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Views.Affine.Syntax
import Vive.C.Views.Worker.Dispatch

/-! Match a point action with its corresponding residual label.
    A successful action reaches the following point action and
    its failure retains the external target. -/
namespace Vive.C.Views.Affine
open Scalar (Place Expr)

def Action.block (a : Action) (k : String) : Block :=
  match a with
  | .assign p e => .assign p e k
  | .byte check op => .byte check {op with success := k}
  | .packed op => .packed {op with success := k}
  | .call site => .call {site with yes := k}

def target : Block → Option String
  | .assign _ _ k => some k
  | .byte _ op => some op.success
  | .packed op => some op.success
  | .call site => some site.yes
  | _ => none

def Control (g : Guard) (body exit : String) (b : Block) :=
  let x := Counted.operand g.cursor
  let limit := g.count.term
  b = .branch (.binary .lt x limit) body exit ∨ b = .branch (.binary .le limit x) exit body
instance : Decidable (Control g body exit b) := by unfold Control; infer_instance

def body? (p : Loop) (w : Worker) : Option String := do
  let .branch _ y n ← w.fetch p.fallback | none
  return if n = p.exit then y else n

end Vive.C.Views.Affine
