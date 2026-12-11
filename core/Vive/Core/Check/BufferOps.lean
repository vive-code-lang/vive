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
  | ["buffer.copy_from_slice", a, first, stop, b] =>
    let (buf, src) ← correspondingSlice a b "buffer.copy_from_slice"
    return .copyFromSlice buf (← w first) (← w stop) src
  | ["buffer.release_empty", a] => return .releaseEmpty (← buffer a)
  | _ => malformedInstruction words

def compactElem (d : OperandScope) (i : Nat) : Result Ty := do
  let .compact t := (d.slot i).ty | throw "expected a compaction cursor"
  return t

def resolveCompactOp (next : OpReader) (p : Program) (d : OperandScope) (words : List String) : Result Op := do
  let i := d.index
  let w := d.word
  let dst := fun n => d.typed n .word
  let buffer := bufferSlot d
  match words with
  | ["compact.len", out, source] =>
    let src ← i source
    match (d.slot src).ty with
    | .compact _ | .ref (.compact _) => return .len (← dst out) src
    | _ => throw "compact.len requires a compaction cursor or a reference to one"
  | ["compact.open", dst, src] =>
    let b ← buffer src
    return .compactOpen (← d.typed dst (.compact (← bufferElem d b))) b (.lit 0)
  | ["compact.open", dst, src, start] =>
    let b ← buffer src
    return .compactOpen (← d.typed dst (.compact (← bufferElem d b))) b (← w start)
  | ["compact.close", dst, src] =>
    let c ← i src
    return .compactClose (← d.typed dst (.buf (← compactElem d c))) c
  | [op@"compact.next", src, item] | [op@"compact.next_back", src, item] | [op@"compact.keep", src, item] =>
    let c ← i src
    let j ← d.typed item (← compactElem d c)
    if op == "compact.keep" then return .compactKeep c j
    return if op == "compact.next_back" then .compactNextBack c j else .compactNext c j
  | ["compact.last", dst, src] =>
    let c ← i src
    return .compactLast (← d.ref dst (← compactElem d c)) c
  | _ => next p d words

end Vive.Core.Check
