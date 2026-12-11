-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.Operands
import Vive.Core.IR.FieldLookup

/-! Resolve instructions on sparse indexed storage and shared views of its cells. -/
namespace Vive.Core.Check

def slotsElem (d : OperandScope) (i : Nat) : Result Ty := do
  let slot := d.slot i
  let .slots elem := slot.ty | throw s!"'{slot.name}' is not indexed storage"
  return elem

def OperandScope.destination (d : OperandScope) (view ticket : String) : Result (Nat × Nat × Ty) := do
  let root ← d.index view
  let .ref (.destinations elem) := (d.slot root).ty | throw s!"'{view}' is not a destination arena view"
  let claim ← d.typed ticket (.destination elem)
  unless (d.slot claim).exactRoot? == some (d.slot root).name do
    throw s!"destination '{ticket}' belongs to a different arena view"
  pure (root, claim, elem)

def resolveSparseOp (records : List Record) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  let indexed := fun n => do let j ← i n; let _ ← slotsElem d j; pure j
  let readableSlots := fun n => do
    let src ← i n
    match (d.slot src).ty with
    | .slots elem | .ref (.slots elem) => pure (src, elem)
    | _ => throw s!"'{n}' is not indexed storage or a reference to it"
  match words with
  | ["slots.prepare", pool, size] =>
    let root ← i pool
    unless (d.slot root).ty matches .destinations _ do throw "slots.prepare requires destinations<T>"
    return .destination (.prepare root (← w size))
  | ["slots.claim", ticket, view, index] =>
    let (a,b,_) ← d.destination view ticket
    return .destination (.claim b a (← w index))
  | ["slots.fill", view, ticket, item] =>
    let (a,b,elem) ← d.destination view ticket
    return .destination (.fill a b (← d.typed item elem))
  | ["slots.cancel", view, ticket] =>
    let (a,b,_) ← d.destination view ticket
    return .destination (.cancel a b)
  | ["slots.finish", output, pool] =>
    let out ← indexed output
    return .destination (.finish out (← d.typed pool (.destinations (← slotsElem d out))))
  | ["slots.init", a, b] => return .sinit (← indexed a) (← w b)
  | ["slots.reserve", a, b] => return .reserve (← indexed a) (← w b)
  | ["slots.len", a, b] => return .slen (← dst a) (← readableSlots b).1
  | ["slots.mask", a, b, start] => return .smask (← dst a) (← readableSlots b).1 (← w start)
  | ["slots.find", a, b, start, limit] => return .sfind (← dst a) (← readableSlots b).1 (← w start) (← w limit)
  | ["slots.capacity", a, b] => return .scap (← dst a) (← readableSlots b).1
  | ["slots.has", a, b] => return .shas (← readableSlots a).1 (← w b)
  | ["slots.borrow", a, b, index] =>
    let (src, elem) ← readableSlots b
    return .borrowCell (← d.ref a elem) src (← w index)
  | ["slots.put", a, b, c] => let j ← i a; return .sput j (← w b) (← d.typed c (← slotsElem d j))
  | ["slots.take", a, b, c] => let j ← i a; return .stake j (← w b) (← d.typed c (← slotsElem d j))
  | ["slots.exchange_field", a, index, field, item] =>
    let table ← i a
    let .named n args ← slotsElem d table | throw "expected indexed records"
    let some r := findDecl? records Record.name n | throw s!"unknown record '{n}'"
    unless r.canOpenAt d.decl.layoutSite && !r.isHostOwned && r.cases.isEmpty do
      throw s!"fields of '{n}' are not accessible here"
    let some (k,t) := r.fieldType? args field
      | throw s!"unknown field '{field}' of '{n}'"
    let value ← d.typed item t
    if table == value then throw "a slot field exchange needs a separate value"
    return .exchangeField table (← w index) k value
  | ["slots.release_empty", a] => return .releaseEmpty (← indexed a)
  | ["slots.rotate", table, first, cut, stop] =>
    return .srotate (← indexed table) (← w first) (← w cut) (← w stop)
  | ["slots.move_within", table, first, stop, dest] =>
    return .smoveWithin (← indexed table) (← w first) (← w stop) (← w dest)
  | ["slots.move", source, srcIndex, target, dstIndex] =>
    let src ← indexed source; let dst ← indexed target
    expectTy (d.slot dst) (d.slot src).ty
    return .smove src (← w srcIndex) dst (← w dstIndex)
  | _ => malformedInstruction words

end Vive.Core.Check
