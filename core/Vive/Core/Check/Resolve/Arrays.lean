-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.ByteLayout
import Vive.Core.IR.Object.Selection
import Vive.Core.TypeBindings
import Vive.Core.Check.Operands

/-! Resolve typed views, inline arrays, array prefixes and slices. -/
namespace Vive.Core.Check

def openView (records : List Record) (d : OperandScope) (a b offset count : String)
    (integerBytes : Bool) : Result Op := do
  let target := (d.slot (← d.index a)).ty
  let src ← d.index b
  let parent := (d.slot src).ty
  if integerBytes && !(parent.isIntegerView && target.isByteView) then
    throw "view.int_bytes expects an unrestricted integer view and a byte window"
  unless target.isWindow do throw "expected a typed view or byte window destination"
  unless parent.isWindow do throw "view.open requires a byte or typed view source"
  if target.isExclusiveView && !parent.isExclusiveView then throw "view.open requires a mutable parent for a mutable child"
  let dst ← d.loan a target
  let opening ← ObjectShape.opening records parent target
  return .object (.view dst src (← d.word offset) (← d.word count) opening)

def prefixCell (d : OperandScope) (name : String) : Result (Nat × Nat × Ty) := do
  let index ← d.index name
  let .arrayPrefix n elem := (d.slot index).ty | throw "expected an inline array prefix"
  return (index,n,elem)

def resolveArrayOp (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  match words with
  | ["slice.find_byte", a, b, needle] | ["slice.rfind_byte", a, b, needle] =>
    return .octetFind (← dst a) (← d.typed b (.slice .octet)) (← d.typed needle .octet)
      (words.head? == some "slice.rfind_byte")
  | ["view.open", a, b, offset, count] => openView p.records d a b offset count false
  | ["view.int_bytes", a, b, offset, count] => openView p.records d a b offset count true
  | "view.project" :: a :: b :: index :: path =>
    let src ← i b
    let .view mutableParent outer := (d.slot src).ty | throw "expected a typed view source"
    let target := (d.slot (← i a)).ty
    let elem ← match target with
      | .view _ t => pure (some t)
      | .bytes | .mutbytes | .packedBytes .. => pure none
      | _ => throw "expected a typed view or byte window destination"
    if target.isExclusiveView && !mutableParent then throw "view.project requires a mutable parent for a mutable projection"
    let dst ← d.loan a target
    let field ← ObjectShape.selectWindow p.records outer elem path
    return .object (.project dst src (← w index) field)
  | ["view.len", a, b] =>
    let src ← i b
    unless (d.slot src).ty matches .view .. do throw "expected a typed view"
    return .len (← dst a) src
  | ["view.read", a, b, index] =>
    let src ← i b
    let .view _ elem := (d.slot src).ty | throw "expected a typed view"
    return .object (.read (← d.typed a elem) src (← w index) (← ObjectShape.ofType p.records elem))
  | ["view.write", a, index, b] =>
    let target ← i a
    let .view true elem := (d.slot target).ty | throw "view.write requires a mutable typed view"
    return .object (.write target (← w index) (← d.typed b elem) (← ObjectShape.ofType p.records elem))
  | ["array.begin", out] =>
    let (cursor,n,_) ← prefixCell d out
    return .object (.beginPrefix cursor n)
  | ["array.open", out, src] =>
    let (cursor,n,elem) ← prefixCell d out
    return .object (.openPrefix cursor (← d.typed src (.array n elem)) n)
  | ["array.close", out, src] =>
    let (cursor,n,elem) ← prefixCell d src
    return .object (.closePrefix (← d.typed out (.array n elem)) cursor n)
  | [op@"prefix.put", src, value] | [op@"prefix.take", src, value] =>
    let (cursor,n,elem) ← prefixCell d src
    let item ← d.typed value elem
    return .object (if op == "prefix.put" then .pushPrefix cursor item n else .popPrefix cursor item)
  | ["prefix.exchange", src, index, value] =>
    let (cursor,_,elem) ← prefixCell d src
    return .exchange cursor (← w index) (← d.typed value elem)
  | ["array.fill", a, b] =>
    let dst ← i a
    let .array n elem := (d.slot dst).ty | throw "expected an array"
    Requirements.Property.duplicate.check p.records elem
    return .object (.fill dst (← d.typed b elem) n)
  | ["array.len", a, b] =>
    let src ← i b
    unless (d.slot src).ty.referent matches .array .. do throw "expected an array"
    return .len (← dst a) src
  | ["array.get", a, b, index] =>
    let src ← i b
    let .array _ elem := (d.slot src).ty.referent | throw "expected an array"
    return .borrowCell (← d.ref a elem) src (← w index)
  | ["array.exchange", a, index, value] =>
    let src ← i a
    let .array _ elem := (d.slot src).ty | throw "expected an exclusive array"
    return .exchange src (← w index) (← d.typed value elem)
  | "slice.table" :: dst :: home :: rows =>
    let out ← d.typed dst (.slice .bytes)
    let storage ← d.typed home .word
    if out < d.arguments || storage < d.arguments then throw "a descriptor table needs a local destination and home"
    return .host (.table out storage (← rows.mapM (d.typed · .bytes)))
  | ["slice.open", a, b, start, count] =>
    let src ← i b
    let some elem := (d.slot src).ty.sliceElement? |
      throw "slice.open requires an array, buffer, compaction cursor, reference to one of these, or slice"
    return .openSlice (← d.loan a (.slice elem)) src (← w start) (← w count)
  | ["slice.len", a, b] =>
    let src ← i b
    unless ((d.slot src).ty matches .slice _) do throw "slice.len requires a slice"
    return .len (← dst a) src
  | ["slice.eq_words", out, a, b] =>
    return .equalViews (← dst out) (← d.typed a (.slice .word)) (← d.typed b (.slice .word))
  | ["slice.equal", out, a, b] =>
    let left ← i a
    let ty := (d.slot left).ty
    unless ty.isIntegerSlice do throw "slice.equal requires slices of the same integer type"
    return .equalViews (← dst out) left (← d.typed b ty)
  | ["slice.get", a, b, index] =>
    let src ← i b
    let .slice elem := (d.slot src).ty | throw "slice.get requires a slice"
    if elem == .bytes then
      let out ← d.typed a .bytes
      if out < d.arguments then throw "a borrowed parameter cannot be rebound"
      return .host (.get out src (← w index))
    return .borrowCell (← d.ref a elem) src (← w index)
  | _ => malformedInstruction words

end Vive.Core.Check
