-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Optimize.Loops.Lanes.Address

namespace Vive.Core.Loops.Lanes

private def Lap.span (lap : Lap) (view : Nat) (layout : ByteLayout) (index : Arg) : Option Span := do
  let root ← lap.views[view]?.join
  lap.body.address? lap.cursors root layout (← lap.read index)

def Lap.primitive (lap : Lap) (ty : Nat → Ty) : Op → Option Lap
  | .byteLoad d view index layout | .octetLoad d view index layout => do
    let span ← lap.span view layout index
    let next := lap.term d (.read span)
    return {next with body := {next.body with
      reads := next.body.reads.push span
      readsAfterStore := next.body.readsAfterStore || next.body.store.isSome}}
  | .len d view => do
    let root ← lap.views[view]?.join
    return lap.term d (.extent root)
  | .byteStore view index val layout => do
    guard lap.body.store.isNone
    let s ← lap.span view layout index
    let v ← lap.read val
    let body := {lap.body with
      store := some (s,v)
      tests := lap.body.tests.push ⟨.le,v,.literal layout.maxValue,true⟩}
    return {lap with body}
  | .divmod q r dividend divisor => do
    let .literal n ← lap.read dividend | none
    let .literal d ← lap.read divisor | none
    guard (d != 0)
    return (lap.bind q (some (.literal (n / d)))).bind r (some (.literal (n % d)))
  | op => lap.scalar ty op

end Vive.Core.Loops.Lanes
