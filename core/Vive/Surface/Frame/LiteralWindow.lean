-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.ResultTables.Widths

namespace Vive.Surface.Frame

inductive LiteralWindow where
  | dense (width : Nat)
  | sparse (bits : Nat)

/-- Reject misses before visiting the arms of a literal match. A dense
    interval needs only the bounds test. For a sparse set, count the
    extra subtraction against the number of skipped comparisons. -/
def literalWindow? (keys : List Nat) (arms : Nat) (results : Option (List (List Nat)) := none) :
    Option (Nat × LiteralWindow) := do
  guard (arms > 4)
  let first ← keys.head?
  let lo := keys.foldl min first
  let hi := keys.foldl max first
  let width := hi - lo + 1
  guard (width ≤ 64)
  -- The wildcard is last in source order, first in the collected rows.
  -- Grouped keys can share a single terminal write in the Core plan.
  if let some (wild :: rows) := results then
    let count := keys.length
    if count == arms || wild.length == 1 then
      guard (!(Core.ResultTables.shape? count width rows.toArray (some wild)).any (·.total))
  let bits := keys.foldl (fun mask k => mask ||| (1 <<< (k-lo))) 0
  if bits + 1 == (1 <<< width) then return (lo, .dense width)
  if hi < 64 then return (0, .sparse (bits <<< lo))
  guard (arms > 5)
  return (lo, .sparse bits)

end Vive.Surface.Frame
