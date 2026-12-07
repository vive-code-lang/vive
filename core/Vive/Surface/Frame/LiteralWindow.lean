-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Surface.Frame

inductive LiteralWindow where
  | dense (width : Nat)
  | sparse (bits : Nat)

/-- Reject misses before visiting the arms of a literal match. A dense
    interval needs only the bounds test. For a sparse set, count the
    extra subtraction against the number of skipped comparisons. -/
def literalWindow? (keys : Array Nat) (arms : Nat) : Option (Nat × LiteralWindow) := do
  guard (arms > 4)
  let first ← keys[0]?
  let lo := keys.foldl min first
  let hi := keys.foldl max first
  let width := hi - lo + 1
  guard (width ≤ 64)
  let bits := keys.foldl (fun mask k => mask ||| (1 <<< (k-lo))) 0
  if bits + 1 == (1 <<< width) then return (lo, .dense width)
  if hi < 64 then return (0, .sparse (bits <<< lo))
  guard (arms > 5)
  return (lo, .sparse bits)

end Vive.Surface.Frame
