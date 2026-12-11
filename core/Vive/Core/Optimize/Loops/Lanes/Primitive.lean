-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Address
import Vive.Core.Optimize.Loops.Lanes.Transfer

namespace Vive.Core.Loops.Lanes

private def Lap.span (lap : Lap) (view : Nat) (layout : ByteLayout) (index : Arg) : Option Span := do
  let start ← lap.project? view index layout.bytes (by cases layout <;> decide)
  let span := { start.val with layout,tailFits := start.property }
  if let some (.word b) := span.base then
    if span.contiguous && span.offset == 0 && b.scale == span.scale && b.divisor == 1 then
      let checked := { span with base := some (.cell b.axis b.scale.toUInt64) }
      if lap.body.tests.any (fun test => (test.cellProduct? lap.body).any checked.matchesProduct) then return checked
  return span

def Lap.load (lap : Lap) (dst : Nat) (source : Term) : Lap :=
  let next := lap.term dst source
  if lap.body.stores.isEmpty then next
  else {next with body := {next.body with readsAfterStore := true}}

def Lap.primitive (lap : Lap) (ty : Nat → Ty) : Op → Option Lap
  | .byteLoad d view index layout | .octetLoad d view index layout => do
    let source ← match lap.span view layout index with
      | some span => pure (Term.read span)
      | none => do
        let .whole root ← lap.views[view]?.join | none
        guard ((ty view).byteCarrier == .bytes)
        pure (.gather root layout (← lap.read index))
    return lap.load d source
  | .len d view => do
    match ← lap.views[view]?.join with
    | .whole root => return lap.term d (.extent root)
    | .slice _ count _ => return lap.bind d (some (.literal count.toUInt64))
  | .byteStore view index val layout => do
    let s ← lap.span view layout index
    let v ← lap.read val
    let body := {lap.body with
      stores := Stores.add lap.body.stores s v
      tests := lap.body.tests.push ⟨.le,v,.literal layout.maxValue,true⟩}
    return {lap with body}
  | .divmod q r dividend divisor => do
    let .literal n ← lap.read dividend | none
    let .literal d ← lap.read divisor | none
    guard (d != 0)
    return (lap.bind q (some (.literal (n / d)))).bind r (some (.literal (n % d)))
  | op => do
    if let .scalar _ instruction := op then
      guard (!lap.body.ambient || !instruction.arithmetic)
    lap.scalar ty op

end Vive.Core.Loops.Lanes
