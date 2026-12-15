-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Body

/-! Width choices shared by worker preparation and lane expression emission. -/
namespace Vive.Core.Native.SignedLanes

open Loops.Lanes

def ranges? (plan : Plan p) : Option WordRanges := do
  guard (!plan.hasFloat && plan.fittedMap)
  let rs := plan.ranges.get
  guard (rs.facts.any fun r => UInt32.size ≤ r.upper && r.signed32)
  return rs

/-- A sign-extended Int32 shifts to its sign for every Core count ≥ 32.
    Clamp the effective count before using the existing 32-bit signed helper. -/
def shift32? (plan : Plan p) (node : Term) : Option (Value × UInt64) := do
  let .binary (.ashr .u64) a (.literal k) := node | none
  guard (plan.signed32 a)
  return (a,(min 31 (k.toNat % 64)).toUInt64)

/-- Lane expressions can introduce a signed extension or narrow a wider shift. -/
def shifts (plan : Plan p) (widths : Array IR.WordWidth) : Array IR.WordWidth := Id.run do
  let mut widths := widths
  let narrow := deferredIndex fun _ => (ranges? plan).isSome
  for node in plan.body.terms do
    let .binary (.ashr w) .. := node | continue
    let w := if w == .u64 && narrow.get && (shift32? plan node).isSome then .u32 else w
    unless widths.contains w do widths := widths.push w
  return widths

/-- Every integer up to twice the implicit leading bit is exact in binary64.
    Prefer a signed input when the proven nonnegative bound fits it. -/
def binary64Input? (upper : Nat) : Option WordRep :=
  if upper < 2^31 then some .signed32
  else if upper < UInt32.size then some .unsigned32
  else if upper ≤ binary64WordLimit then some .word
  else none

end Vive.Core.Native.SignedLanes
