-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.State

namespace Vive.Core.Reference
namespace ObjectCodec

inductive Carrier : Value → UInt64 → Prop
  | word : Carrier (.word w) w
  | octet : Carrier (.octet b) b.toUInt64
  | fp : Carrier (.fp p bits) bits.toNat.toUInt64

/-- The unsigned carrier for inline bytes and host results. Interpretation of
    signed integers and floating bits belongs to the declared type. -/
@[inline] def raw? : Value → Option UInt64
  | .word w => some w
  | .octet b => some b.toUInt64
  | .fp _ bits => some bits.toNat.toUInt64
  | _ => none

theorem Carrier.raw (c : Carrier v bits) : raw? v = some bits := by cases c <;> rfl

end ObjectCodec

/-- Read a live host result without changing its signed or floating bit pattern. -/
def readScalar (slots : Slots) (i : Nat) : Result UInt64 := do
  let some bits := ObjectCodec.raw? (← liveAt slots i) | throw "reference: expected scalar"
  return bits

theorem ObjectCodec.Carrier.read (h : ObjectCodec.Carrier v bits) (live : liveAt slots i = .ok v) :
    readScalar slots i = .ok bits := by
  simp [readScalar,live,h.raw,bind,Except.bind,pure,Except.pure]

end Vive.Core.Reference
