-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Resources.Factory.Workers

namespace Vive.C.Resources.Factory
open Scalar (Place Expr)
open Objects.Machine (Code)

structure Gate where
  data : Array UInt8
  first : UInt64
  count : UInt64
  deriving Repr

private def unsigned : Expr → Option UInt64
  | .literal ty (.ofNat n) => if ty == .u64 && n < 2^64 then some n.toUInt64 else none
  | _ => none

/-- The first invocation receives the physical octets from its
    initialized local. The nested helper opens a byte-sized view
    and its status determines whether forwarding continues. -/
def gate (u : TranslationUnit) (w : Worker) : Option (Gate × String) := do
  let data ← w.literal
  guard (data.size < 2^64)
  let [src] := w.code.worker.locals | none
  let call ← rawCall w.code w.code.worker.entry [⟨src.place,false⟩]
  guard (exit w.code call.no == some false)
  let target ← delegate w.code call.yes
  let callee ← find u call.symbol
  guard callee.literal.isNone
  let c := callee.code
  let [x] := c.worker.params | none
  let [dst] := c.worker.locals | none
  guard (x.ty == "vv_bytes" && !x.pointer && dst.ty == "vv_bytes" && !dst.pointer && !dst.constant)
  let .object (.window left right i n 1 1 .fromBytes y z) ← c.fetch c.worker.entry | none
  guard (decide (left = dst.place ∧ right = x.place) && ends c y z)
  return (⟨data,← unsigned i,← unsigned n⟩,target)

def Gate.test (g : Gate) (addr : UInt64) :=
  ((Objects.View.mk 0 0 g.data.size.toUInt64).window addr g.first g.count 1 1).isSome

end Vive.C.Resources.Factory
