import Vive.Core.Check.Operands

/-! Resolve operations on owned buffers and borrowed buffer descriptors. -/
namespace Vive.Core.Check

def bufferElem (d : OperandScope) (i : Nat) : Result Ty := do
  let slot := d.slot i
  let .buf elem := slot.ty | throw s!"'{slot.name}' is not a buffer"
  return elem

def bufferSlot (d : OperandScope) (name : String) : Result Nat := do
  let i ← d.index name
  let _ ← bufferElem d i
  return i

def resolveBufferOp (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  let buffer := bufferSlot d
  let correspondingSlice := fun bufName sourceName (operation : String) => do
    let buf ← buffer bufName
    let source ← i sourceName
    unless (d.slot source).ty == .slice (← bufferElem d buf) do
      throw s!"{operation} requires a slice of the same element type"
    return (buf, source)
  let readableBuffer := fun n => do
    let src ← i n
    match (d.slot src).ty with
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
    return .borrowCell (← d.ref a elem) src (← w index)
  | ["buffer.from_cell", dst, src] =>
    let cell ← i src
    let .cell elem := (d.slot cell).ty | throw "buffer.from_cell requires an owned cell"
    return .cellStorage (← d.typed dst (.buf elem)) cell false
  | ["buffer.put", a, b] => let j ← i a; return .put j (← d.typed b (← bufferElem d j))
  | ["buffer.take", a, b] => let j ← i a; return .take j (← d.typed b (← bufferElem d j))
  | ["buffer.exchange", a, index, value] =>
    let j ← buffer a
    return .exchange j (← w index) (← d.typed value (← bufferElem d j))
  | ["buffer.swap", a, left, right] => return .swap (← buffer a) (← w left) (← w right)
  | ["buffer.copy_within", a, first, stop, dest] =>
    return .copyWithin (← buffer a) (← w first) (← w stop) (← w dest)
  | ["buffer.extend_within", a, first, stop] =>
    return .extendWithin (← buffer a) (← w first) (← w stop)
  | ["buffer.extend_from_slice", a, b] =>
    let (buf, src) ← correspondingSlice a b "buffer.extend_from_slice"
    return .appendSlice buf src
  | ["buffer.reverse_range", a, first, count] => return .reverseRange (← buffer a) (← w first) (← w count)
  | ["buffer.fill", a, first, stop, seed] =>
    let j ← buffer a
    return .fillRange j (some (← w first)) (← w stop) (← d.typed seed (← bufferElem d j))
  | ["buffer.extend_to", a, stop, seed] =>
    let j ← buffer a
    return .fillRange j none (← w stop) (← d.typed seed (← bufferElem d j))
  | ["buffer.copy_from_slice", a, first, stop, b] =>
    let (buf, src) ← correspondingSlice a b "buffer.copy_from_slice"
    return .copyFromSlice buf (← w first) (← w stop) src
  | ["buffer.release_empty", a] => return .releaseEmpty (← buffer a)
  | _ => malformedInstruction words

end Vive.Core.Check
