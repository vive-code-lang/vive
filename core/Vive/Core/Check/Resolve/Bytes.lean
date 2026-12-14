-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Core.Check.Operands

/-! Resolve byte windows, spans and word owners. -/
namespace Vive.Core.Check

def resolveByteOp (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  let byteView := fun n => do
    let j ← i n
    unless (d.slot j).ty.octetCarrier.isByteView do throw s!"'{n}' is not a byte view"
    pure j
  let writableBytes := fun n => do
    let j ← i n
    let slot := d.slot j
    unless slot.ty.octetCarrier == .mutbytes do throw (typeMismatch slot (.bytesOf true slot.ty.packedFormat?))
    pure j
  match words with
  | ["alloc", a, b] | ["owner.new", a, b] => return .alloc (← d.typed a .owner) (← w b)
  | ["grow", a, b] | ["owner.grow", a, b] => return .reserve (← d.typed a .owner) (← w b)
  | "owner.from" :: target :: values => return .fromWords (← d.typed target .owner) (← values.mapM w)
  | ["store", a, b, c] | ["owner.store", a, b, c] => return .store (← d.typed a .owner) (← w b) (← w c)
  | ["load", a, b, c] | ["owner.load", a, b, c] => return .load (← dst a) (← d.typed b .owner) (← w c)
  | ["owner.len", a, b] => return .len (← dst a) (← d.typed b .owner)
  | "bytes.window" :: name :: parent :: start :: count :: args =>
    let result ← byteView name
    let src ← byteView parent
    if (result < d.arguments && (d.slot result).origins.isNone) || result == src then
      throw "a byte window requires a local or rooted result descriptor"
    unless (d.slot result).ty.acceptsByteWindow (d.slot src).ty do throw "a shared window cannot grant mutable access"
    let series ← match args with
      | [] => pure none
      | [pitch, rows, index] => pure (some ⟨← w pitch, ← w rows, ← w index⟩)
      | _ => throw "expected bytes.window child parent first width [pitch rows index]"
    return .openWindow ⟨result,src,(← w start),(← w count),series⟩
  | ["span.open", a, b, start, count] =>
    let view ← d.typed a .span
    let src ← i b
    if view < d.arguments then throw "a borrowed parameter cannot be rebound"
    unless [.owner, .span, .ref .owner].contains (d.slot src).ty do throw "span.open requires an owner or span"
    return .openSpan view src (← w start) (← w count)
  | ["span.len", a, b] => return .len (← dst a) (← d.typed b .span)
  | ["span.load", a, b, c] => return .load (← dst a) (← d.typed b .span) (← w c)
  | ["bytes.len", a, b] => return .len (← dst a) (← byteView b)
  | ["bytes.load", a, b, c] => return .byteLoad (← dst a) (← byteView b) (← w c) .u8
  | ["bytes.read", a, b, c, layout] =>
    return .byteLoad (← dst a) (← byteView b) (← w c) (← ByteLayout.parse layout)
  | ["bytes.store", a, b, c] => return .byteStore (← writableBytes a) (← w b) (← w c) .u8
  | ["bytes.write", a, b, layout, c] =>
    return .byteStore (← writableBytes a) (← w b) (← w c) (← ByteLayout.parse layout)
  | ["slice.read", a, b, index, layout] =>
    return .octetLoad (← dst a) (← d.typed b (.slice .octet)) (← w index) (← ByteLayout.parse layout)
  | ["bytes.equal", out, a, b] => return .equalViews (← dst out) (← byteView a) (← byteView b)
  | _ => malformedInstruction words

end Vive.Core.Check
