import Vive.Values.Check.Arguments

/-! Resolve operations on owned buffers and borrowed buffer descriptors. -/
namespace Vive.Values.Check

def bufferElem (d : Proc) (i : Nat) : Result Ty := do
  let slot := slotAt d i
  let .buf elem := slot.ty | throw s!"'{slot.name}' is not a buffer"
  return elem

def bufferSlot (d : Proc) (name : String) : Result Nat := do
  let i ← slotIndex d name
  let _ ← bufferElem d i
  return i

private def scalarBuffer (d : Proc) (name : String) : Result Nat := do
  let j ← slotIndex d name
  unless (← bufferElem d j).isScalar do throw s!"'{name}' needs a buffer of scalar elements"
  return j

def resolveBufferOp (d : Proc) (words : List String) : Result Op := do
  let i := slotIndex d
  let w := wordArg d
  let dst := fun n => typedSlot d n .word
  let buffer := bufferSlot d
  let scalarSlice := fun bufName sourceName (operation : String) => do
    let buf ← scalarBuffer d bufName
    let source ← i sourceName
    unless (slotAt d source).ty == .slice (← bufferElem d buf) do
      throw s!"{operation} requires a slice of the same scalar type"
    return (buf, source)
  let readableBuffer := fun n => do
    let src ← i n
    match (slotAt d src).ty with
    | .buf elem | .ref (.buf elem) => pure (src, elem)
    | _ => throw s!"'{n}' is not a buffer or a reference to one"
  match words with
  | ["buffer.init", a, b] => return .init (← buffer a) (← w b)
  | ["buffer.reserve", a, b] => return .reserve (← buffer a) (← w b)
  | ["buffer.shrink_to", a, b] => return .shrinkTo (← buffer a) (← w b)
  | ["buffer.len", a, b] => return .len (← dst a) (← readableBuffer b).1
  | ["buffer.capacity", a, b] => return .capacity (← dst a) (← readableBuffer b).1
  | ["buffer.borrow", a, b, index] =>
    let (src, elem) ← readableBuffer b
    return .borrowCell (← localRef d a elem) src (← w index)
  | ["buffer.put", a, b] => let j ← i a; return .put j (← typedSlot d b (← bufferElem d j))
  | ["buffer.take", a, b] => let j ← i a; return .take j (← typedSlot d b (← bufferElem d j))
  | ["buffer.exchange", a, index, value] =>
    let j ← buffer a
    return .exchange j (← w index) (← typedSlot d value (← bufferElem d j))
  | ["buffer.swap", a, left, right] => return .swap (← buffer a) (← w left) (← w right)
  | ["buffer.copy_within", a, first, stop, dest] =>
    return .copyWithin (← scalarBuffer d a) (← w first) (← w stop) (← w dest)
  | ["buffer.extend_within", a, first, stop] =>
    return .extendWithin (← scalarBuffer d a) (← w first) (← w stop)
  | ["buffer.extend_from_slice", a, b] =>
    let (buf, src) ← scalarSlice a b "buffer.extend_from_slice"
    return .appendSlice buf src
  | ["buffer.reverse_range", a, first, count] => return .reverseRange (← buffer a) (← w first) (← w count)
  | ["buffer.copy_from_slice", a, first, stop, b] =>
    let (buf, src) ← scalarSlice a b "buffer.copy_from_slice"
    return .copyFromSlice buf (← w first) (← w stop) src
  | ["buffer.release_empty", a] => return .releaseEmpty (← buffer a)
  | _ => malformedInstruction words

end Vive.Values.Check
