-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.State
import Vive.Core.IR.Operation
import Vive.Core.RowWindows

/-! Read typed operands and project fields without updating the frame. -/
namespace Vive.Core.Reference

def readArg (slots : Slots) : Arg → Result UInt64
  | .lit n => pure n
  | .reg i => do
    let .word n ← liveAt slots i | throw "reference: expected word"
    return n

def readWindowStart (slots : Slots) (origin : Arg) (extent width : UInt64)
    (series : Option (WindowSeries Arg)) : Result (Option UInt64) := do
  let first ← readArg slots origin
  let some series := series | return some first
  return ByteRanges.RowWindows.offset? extent first width
    (← readArg slots series.pitch) (← readArg slots series.rows) (← readArg slots series.index)

def readBuffer (slots : Slots) (i : Nat) : Result (Nat × Array Value) := do
  match ← liveAt slots i with
  | .buffer cap live | .reference (.buffer cap live) => return (cap, live)
  | _ => throw "reference: expected buffer"

def readSlice (slots : Slots) (i : Nat) : Result (Subarray Value) := do
  let .slice values lo hi ← liveAt slots i | throw "reference: expected a slice"
  return values.toSubarray lo hi

def readCompact (slots : Slots) (i : Nat) : Result (Nat × Compaction Value) := do
  let .compact cap state ← liveAt slots i | throw "reference: expected compaction cursor"
  return (cap, state)

def readSharedCompact (slots : Slots) (i : Nat) : Result (Nat × Compaction Value) := do
  let .compact cap state := (← liveAt slots i).referent | throw "reference: expected compaction cursor"
  return (cap, state)

def readWords (slots : Slots) (i : Nat) : Result (Subarray UInt64) := do
  match ← liveAt slots i with
  | .owner _ cells => return cells.toSubarray
  | .span cells => return cells
  | .reference (.owner _ cells) => return cells.toSubarray
  | _ => throw "reference: expected an owner or span"

def readIndexed (slots : Slots) (i : Nat) : Result (Nat × Array (Option Value)) := do
  match ← liveAt slots i with
  | .indexed n cells | .reference (.indexed n cells) => return (n, cells)
  | _ => throw "reference: expected indexed storage"

def readLength (slots : Slots) (i : Nat) : Result Nat := do
  match ← liveAt slots i with
  | .owner _ cells | .reference (.owner _ cells) => return cells.size
  | .span cells => return cells.size
  | .record xs | .reference (.record xs) => return xs.length
  | .slice _ start stop => return stop - start
  | .byteView view => return view.length
  | .buffer _ cells | .reference (.buffer _ cells) => return cells.size
  | .compact _ cursor | .reference (.compact _ cursor) => return cursor.pending.size
  | _ => throw "reference: expected owned storage"

def variantAt (slots : Slots) (i : Nat) (borrowed : Bool) : Result (Nat × List Value) := do
  let source ← liveAt slots i
  let value ← if borrowed then do
    let .reference target := source | throw "reference: expected borrowed variant"
    pure target
    else pure source
  let .record (.word active :: payload) := value | throw "reference: expected variant"
  return (active.toNat,payload)

def readByteView (slots : Slots) (i : Nat) : Result ByteView := do
  let .byteView view ← liveAt slots i | throw "reference: expected a byte view"
  return view

def readFloat (slots : Slots) (p : IEEE.Precision) (i : Nat) : Result (IEEE.Raw p) := do
  let .fp q bits ← liveAt slots i | throw s!"reference: expected {p.spelling} at slot {i}"
  if same : q = p then return same ▸ bits
  throw s!"reference: expected {p.spelling} at slot {i}"

def readFields (root : Value) (path : List Nat) : Result Value :=
  path.foldlM (init := root) fun record field => do
    let .record fields := record | throw "reference: expected a record"
    let some v := fields[field]? | throw "reference: invalid field"
    return v

def readRoot (slots : Slots) (src : Nat) (indirect : Bool) : Result Value := do
  let v ← liveAt slots src
  if indirect then
    match v with
    | .reference target => pure target
    | _ => throw "reference: expected a shared reference"
  else pure v

/-- Read the checked path without moving the record or any of its other fields. -/
def readPlace (slots : Slots) (src : Nat) (path : PlacePath) : Result Value :=
  readRoot slots src path.indirect >>= fun root => readFields root path.fieldsRev.reverse

theorem readPlace_same (h : liveAt s a = liveAt s b) :
    readPlace s a path = readPlace s b path := by
  simp only [readPlace,readRoot,h]

/-- Composing field borrows observes exactly the value obtained by projecting
    in stages, including an error at either stage. -/
theorem readPlace_extend (slots : Slots) (src : Nat) (path : PlacePath) (fields : List Nat) :
    readPlace slots src (path.extend fields) =
      (readPlace slots src path >>= fun v => readFields v fields.reverse) := by
  simp only [readPlace, PlacePath.extend, readFields, List.reverse_append, List.foldlM_append, bind_assoc]

def readInteger (slots : Slots) : Arg → Result UInt64
  | .reg i => do
    match ← liveAt slots i with
    | .octet n => return n.toUInt64
    | .word n => return n
    | _ => throw "reference: expected integer"
  | .lit n => return n

def integerValue (d : IntDomain) (n : UInt64) : Value :=
  if d == .octet then .octet n.toUInt8 else .word n

end Vive.Core.Reference
