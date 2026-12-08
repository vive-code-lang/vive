-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Expression

namespace Vive.Core.Loops.Lanes

/-- Represent an origin minus the cursor's byte displacement using
    the wrapping scale already used by descending spans. -/
private def displacement? (cursors : Array Nat) (op : Bin) (a b : Affine.Index) : Option Affine.Index := do
  if let some i := a.binary? op b then return i
  guard (op matches .sub)
  let [t] := b.terms | none
  guard (cursors.contains t.axis && !a.terms.any (fun u => cursors.contains u.axis))
  guard (b.base.isNone && b.offset == 0 && t.scale < UInt64.size && t.divisor == 1)
  a.add? {terms := [{t with scale := UInt64.size - t.scale}]}

/-- Follow only definitions that feed this access. A captured input becomes
    the row origin, while an advancing input supplies the lane coordinate.
    The completed lap verifies that each captured origin stays invariant. -/
def Body.address? (body : Body) (cursors : Array Nat) (view : Nat)
    (layout : ByteLayout) (index : Value) : Option Span := do
  Span.project? view layout (← (project body.terms.size index).run' {}) cursors
where
  project : Nat → Value → StateM (Std.HashMap Nat (Option Affine.Index)) (Option Affine.Index)
    | _, .literal n => pure (some {offset := n.toNat})
    | _, .input i => pure (some (.coordinate i))
    | 0, .term _ => pure none
    | fuel+1, .term k => do
      if let some saved := (← get)[k]? then return saved
      let result ← match body.terms[k]? with
        | some (.extent view) => pure (some {base := some view})
        | some (.binary op x y) => do
          let a ← project fuel x
          let b ← project fuel y
          pure (do displacement? cursors op (← a) (← b))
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
