-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Expression

namespace Vive.Core.Loops.Lanes

/-- Follow only definitions that feed this access. A captured input becomes
    the row origin, while an advancing input supplies the lane coordinate.
    The completed lap verifies that each captured origin stays invariant. -/
def Body.address? (body : Body) (cursors : Array Nat) (view : Nat)
    (layout : ByteLayout) (index : Value) : Option Span := do
  Span.project? view layout (← (project body.terms.size index).run' {})
where
  project : Nat → Value → StateM (Std.HashMap Nat (Option Affine.Index)) (Option Affine.Index)
    | _, .literal n => pure (some {offset := n.toNat})
    | _, .input i => pure (some (if cursors.contains i then .coordinate i else {base := some i}))
    | 0, .term _ => pure none
    | fuel+1, .term k => do
      if let some saved := (← get)[k]? then return saved
      let result ← match body.terms[k]? with
        | some (.binary op x y) => do
          let a ← project fuel x
          let b ← project fuel y
          pure (do (← a).binary? op (← b))
        | _ => pure none
      modify (·.insert k result)
      return result
end Vive.Core.Loops.Lanes
