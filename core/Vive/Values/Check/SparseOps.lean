import Vive.Values.Check.Arguments

/-! Resolve instructions on sparse indexed storage and shared views of its cells. -/
namespace Vive.Values.Check

private def slotsElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .slots elem := slot.ty | throw s!"'{slot.name}' is not indexed storage"
  return elem

def resolveSparseOp (d : Proc) (words : List String) : Result Op := do
  let i := slotIndex d
  let w := wordArg d
  let dst := fun n => typedSlot d n .word
  let indexed := fun n => do let j ← i n; let _ ← slotsElem d j; pure j
  let readableSlots := fun n => do
    let src ← i n
    match (slotAt d src).ty with
    | .slots elem | .ref (.slots elem) => pure (src, elem)
    | _ => throw s!"'{n}' is not indexed storage or a reference to it"
  match words with
  | ["slots.init", a, b] => return .sinit (← indexed a) (← w b)
  | ["slots.reserve", a, b] => return .reserve (← indexed a) (← w b)
  | ["slots.len", a, b] => return .slen (← dst a) (← readableSlots b).1
  | ["slots.mask", a, b, start] => return .smask (← dst a) (← readableSlots b).1 (← w start)
  | ["slots.find", a, b, start, limit] => return .sfind (← dst a) (← readableSlots b).1 (← w start) (← w limit)
  | ["slots.capacity", a, b] => return .scap (← dst a) (← readableSlots b).1
  | ["slots.has", a, b] => return .shas (← readableSlots a).1 (← w b)
  | ["slots.borrow", a, b, index] =>
    let (src, elem) ← readableSlots b
    return .borrowCell (← localRef d a elem) src (← w index)
  | ["slots.put", a, b, c] => let j ← i a; return .sput j (← w b) (← typedSlot d c (← slotsElem d j))
  | ["slots.take", a, b, c] => let j ← i a; return .stake j (← w b) (← typedSlot d c (← slotsElem d j))
  | ["slots.release_empty", a] => return .releaseEmpty (← indexed a)
  | ["slots.rotate", table, first, cut, stop] =>
    return .srotate (← indexed table) (← w first) (← w cut) (← w stop)
  | ["slots.move_within", table, first, stop, dest] =>
    return .smoveWithin (← indexed table) (← w first) (← w stop) (← w dest)
  | ["slots.move", source, srcIndex, target, dstIndex] =>
    let src ← indexed source; let dst ← indexed target
    expectTy (slotAt d dst) (slotAt d src).ty
    return .smove src (← w srcIndex) dst (← w dstIndex)
  | _ => malformedInstruction words

end Vive.Values.Check
