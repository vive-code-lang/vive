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

/-- A fixed field of a bounded window retains its parent stream. Admission
checks the whole call window, including unused prefix and suffix bytes. -/
def Lap.project? (lap : Lap) (view : Nat) (index : Arg) (bytes : Nat)
    (positive : 0 < bytes) : Option {s : Span // s.offset + bytes < UInt64.size} := do
  let offset ← lap.read index
  match ← lap.views[view]?.join with
  | .whole root =>
    let start ← lap.body.address? lap.cursors root .u8 offset
    if fit : start.offset + bytes < UInt64.size then return ⟨start,fit⟩ else none
  | .slice start count outer =>
    let .literal at_ := offset | none
    if fit : at_.toNat + bytes ≤ count then
      let offset := start.offset + at_.toNat
      have room : offset + bytes < UInt64.size := by dsimp only [offset]; omega
      return ⟨{start with offset, layout := .u8, tailFits := by simp only [ByteLayout.bytes]; omega},room⟩
    none

end Vive.Core.Loops.Lanes
