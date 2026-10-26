import Vive.Values.KeyLower
import Vive.Values.Span
import Vive.Values.IndexedBuffer

/-! Reference execution for checked value procedures. Unlike native code, the
    model keeps a vacant slot explicit and never stores an uninitialized element. -/
namespace Vive.Values

/-- Reference allocator policy. maxElements bounds all live owner words plus
    buffer and indexed capacity. Attempt zero is the first nonempty allocation or growth.
    A denied operation takes its normal failure edge. -/
structure RunPolicy where
  maxElements : Nat := 1048576
  denyAttempt : Option Nat := none

/-- External buffers are borrowed, not allocations owned by the program. -/
inductive HostInput where
  | word (n : UInt64) | bytes (data : ByteArray) | mutbytes (data : ByteArray)

structure RunReport where
  ok : Bool
  /-- All named scalar results in formal order on success, empty otherwise. -/
  outputs : List (String × UInt64)
  allocationsAttempted : Nat
  ownersCreated : Nat
  ownersReleased : Array Nat
  elementsHeld : Nat
  fault : Option String := none
  deriving Repr

def RunReport.word (r : RunReport) : Option UInt64 :=
  match r.outputs with | [(_, w)] => some w | _ => none

/-- An ordinary refusal returns to the caller; a fault has already unwound
    the entire value program and is reported to its host. -/
def RunReport.returned (r : RunReport) : Result (Bool × Option UInt64) := do
  if let some message := r.fault then throw message
  if r.ok && r.word.isNone then throw "expected a single word result"
  return (r.ok, r.word)

namespace Reference

/-- The region owns all external bytes. Views carry only bounds relative to it. -/
structure ByteView where
  region : Nat
  start : Nat
  length : Nat
  deriving Inhabited

private def ByteView.window (parent : ByteView) (start count : Nat) : Option ByteView :=
  if start > parent.length || count > parent.length - start then none else
    some { parent with start := if count == 0 then parent.start else parent.start + start, length := count }

inductive Value where
  | word (n : UInt64)
  | owner (id : Nat) (cells : Array UInt64)
  | span (cells : Subarray UInt64)
  | byteView (view : ByteView)
  | reference (target : Value)
  | record (fields : List Value)
  | buffer (capacity : Nat) (live : Array Value)
  | indexed (count : Nat) (cells : Array (Option Value))
  deriving Inhabited

abbrev Slots := Array (Option Value)

def liveAt (slots : Slots) (i : Nat) : Result Value :=
  (slots[i]?.join).elim (.error s!"reference: vacant slot {i}") .ok

def readArg (slots : Slots) : Arg → Result UInt64
  | .lit n => pure n
  | .reg i => do
    let .word n ← liveAt slots i | throw "reference: expected word"
    return n

private def readBuffer (slots : Slots) (i : Nat) : Result (Nat × Array Value) := do
  let .buffer cap live ← liveAt slots i | throw "reference: expected buffer"
  return (cap, live)

def readWords (slots : Slots) (i : Nat) : Result (Subarray UInt64) := do
  match ← liveAt slots i with
  | .owner _ cells => return cells.toSubarray
  | .span cells => return cells
  | .reference (.owner _ cells) => return cells.toSubarray
  | _ => throw "reference: expected an owner or span"

private def readIndexed (slots : Slots) (i : Nat) : Result (Nat × Array (Option Value)) := do
  let .indexed n cells ← liveAt slots i | throw "reference: expected indexed storage"
  return (n, cells)

private def Value.growth : Value → Option (Nat × (Nat → Value))
  | .buffer cap live => some (cap, fun n => .buffer n live)
  | .owner id cells => some (cells.size, fun n => .owner id (IndexedBuffer.extend cells n 0))
  | .indexed count cells => some (cells.size, fun n => .indexed count (IndexedBuffer.extend cells n none))
  | _ => none

structure Memory where
  attempts : Nat := 0
  owners : Nat := 0
  released : Array Nat := #[]
  held : Nat := 0
  regions : Array ByteArray := #[]

def readLength (slots : Slots) (_mem : Memory) (i : Nat) : Result Nat := do
  match ← liveAt slots i with
  | .owner _ cells | .reference (.owner _ cells) => return cells.size
  | .span cells => return cells.size
  | .byteView view => return view.length
  | .buffer _ cells => return cells.size
  | _ => throw "reference: expected owned storage"

private def readByteView (slots : Slots) (i : Nat) : Result ByteView := do
  let .byteView view ← liveAt slots i | throw "reference: expected a byte view"
  return view

private def request (policy : RunPolicy) (mem : Memory) (n : Nat) : Bool × Memory :=
  if n == 0 then (true, mem)
  else
    let allowed := mem.held + n ≤ policy.maxElements && policy.denyAttempt != some mem.attempts
    (allowed, { mem with attempts := mem.attempts + 1, held := if allowed then mem.held + n else mem.held })

/-- Recursive destruction mirrors the specified reverse declaration/index order
    without relying on the C layout or on raw bits left after a move. -/
private partial def release (v : Value) (mem : Memory) : Memory :=
  match v with
  | .word _ | .span _ | .byteView _ | .reference _ => mem
  | .owner id cells => { mem with held := mem.held - cells.size, released := mem.released.push id }
  | .record fields => fields.foldr release mem
  | .buffer cap elems => elems.foldr release { mem with held := mem.held - cap }
  | .indexed _ cells =>
    cells.foldr (fun cell m => cell.elim m (fun v => release v m)) { mem with held := mem.held - cells.size }

structure Effect where
  ok : Bool
  slots : Slots
  mem : Memory

private def newOwner (policy : RunPolicy) (slots : Slots) (mem : Memory) (dst size : Nat)
    (initial : Unit → Result (Array UInt64)) : Result Effect := do
  let (allowed, mem) := request policy mem size
  if !allowed then return ⟨false, slots, mem⟩
  let v := Value.owner mem.owners (← initial ())
  return ⟨true, slots.set! dst v, { mem with owners := mem.owners + 1 }⟩

def runOp (policy : RunPolicy) (slots : Slots) (mem : Memory) : Op → Result Effect
  | .set dst a => do return ⟨true, slots.set! dst (.some (.word (← readArg slots a))), mem⟩
  | .bin fn dst a b => do
    let v := fn.eval (← readArg slots a) (← readArg slots b)
    return ⟨true, slots.set! dst (.some (.word v)), mem⟩
  | .divmod q r a b => do
    let n ← readArg slots a
    let d ← readArg slots b
    if d == 0 then return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! q (.some (.word (n / d)))).set! r (.some (.word (n % d))), mem⟩
  | .cmp fn a b => do return ⟨fn.eval (← readArg slots a) (← readArg slots b), slots, mem⟩
  | .lookup index table => do
    let i := (← readArg slots (.reg index)).toNat
    let some value := table.words[i]? | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! index (.some (.word value)), mem⟩
  | .select fn dst a b yes no => do
    let arg := if fn.eval (← readArg slots a) (← readArg slots b) then yes else no
    return ⟨true, slots.set! dst (.some (.word (← readArg slots arg))), mem⟩
  | .move src dst => do
    let v ← liveAt slots src
    return ⟨true, (slots.set! src none).set! dst v, mem⟩
  | .drop i => do
    let v ← liveAt slots i
    return ⟨true, slots.set! i none, release v mem⟩
  | .pack dst fields => do
    let vs ← fields.mapM (liveAt slots)
    let moved := fields.foldl (fun s i => s.set! i none) slots
    return ⟨true, moved.set! dst (.some (.record vs)), mem⟩
  | .unpack src fields => do
    let .record vs ← liveAt slots src | throw "reference: expected record"
    let moved := (fields.zip vs).foldl (fun (s : Slots) (i,v) => s.set! i v) (slots.set! src none)
    return ⟨true, moved, mem⟩
  | .alloc dst size => do
    let n := (← readArg slots size).toNat
    newOwner policy slots mem dst n fun _ => pure (Array.replicate n 0)
  | .fromWords dst words =>
    newOwner policy slots mem dst words.length fun _ => words.toArray.mapM (readArg slots)
  | .store owner index val => do
    let .owner id cells ← liveAt slots owner | throw "reference: expected owner"
    let i := (← readArg slots index).toNat
    let v ← readArg slots val
    if i ≥ cells.size then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! owner (.some (.owner id (cells.set! i v))), mem⟩
  | .load dst source index => do
    let cells ← readWords slots source
    let i := (← readArg slots index).toNat
    let some v := cells[i]? | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.word v)), mem⟩
  | .byteLoad dst source index layout => do
    let view ← readByteView slots source
    let i := (← readArg slots index).toNat
    if i + layout.bytes > view.length then return ⟨false, slots, mem⟩
    let data := mem.regions[view.region]!
    let start := view.start + i
    let mut value := data[start]!.toUInt64 <<< (layout.shiftAt 0).toUInt64
    for lane in [1:layout.bytes] do
      value := value ||| (data[start+lane]!.toUInt64 <<< (layout.shiftAt lane).toUInt64)
    return ⟨true, slots.set! dst (.some (.word value)), mem⟩
  | .byteStore target index value layout => do
    let view ← readByteView slots target
    let i := (← readArg slots index).toNat
    let v ← readArg slots value
    if i + layout.bytes > view.length || v > layout.maxValue then return ⟨false, slots, mem⟩
    let start := view.start + i
    let mut data := mem.regions[view.region]!
    for lane in [:layout.bytes] do
      data := data.set! (start + lane) (v >>> (layout.shiftAt lane).toUInt64).toUInt8
    return ⟨true, slots, { mem with regions := mem.regions.set! view.region data }⟩
  | .openSpan dst source start count => do
    let cells ← readWords slots source
    let start := (← readArg slots start).toNat
    let count := (← readArg slots count).toNat
    let some view := Span.project cells start count | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.span view)), mem⟩
  | .borrowLocal dst source => do
    return ⟨true, slots.set! dst (.some (.reference (← liveAt slots source))), mem⟩
  | .borrowCell dst store index => do
    let i := (← readArg slots index).toNat
    let value ← match ← liveAt slots store with
      | .buffer _ cells => pure cells[i]?
      | .indexed _ cells => pure (cells[i]?.join)
      | _ => throw "reference: expected element storage"
    let some v := value | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.reference v)), mem⟩
  | .borrowField dst source field => do
    let .reference (.record fields) ← liveAt slots source | throw "reference: expected a borrowed record"
    let some v := fields[field]? | throw "reference: invalid field"
    return ⟨true, slots.set! dst (.some (.reference v)), mem⟩
  | .readRef dst source => do
    let .reference (.word v) ← liveAt slots source | throw "reference: expected a borrowed word"
    return ⟨true, slots.set! dst (.some (.word v)), mem⟩
  | .init dst capacity => do
    let n := (← readArg slots capacity).toNat
    let (allowed, mem) := request policy mem n
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.buffer n #[])), mem⟩
  | .reserve buf capacity => do
    let store ← liveAt slots buf
    let some (old, grow) := store.growth | throw "reference: expected storage"
    let n := (← readArg slots capacity).toNat
    if n ≤ old then return ⟨true, slots, mem⟩
    let (allowed, mem) := request policy mem (n - old)
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (grow n)), mem⟩
  | .len dst buf => do
    let size ← readLength slots mem buf
    return ⟨true, slots.set! dst (.some (.word size.toUInt64)), mem⟩
  | .capacity dst buf => do
    let (cap, _) ← readBuffer slots buf
    return ⟨true, slots.set! dst (.some (.word cap.toUInt64)), mem⟩
  | .put buf elem => do
    let (cap, live) ← readBuffer slots buf
    if live.size ≥ cap then return ⟨false, slots, mem⟩
    let v ← liveAt slots elem
    return ⟨true, (slots.set! elem none).set! buf (.some (.buffer cap (live.push v))), mem⟩
  | .take buf elem => do
    let (cap, live) ← readBuffer slots buf
    let some v := live.back? | return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! buf (.some (.buffer cap live.pop))).set! elem v, mem⟩
  | .exchange buf index elem => do
    let (cap, live) ← readBuffer slots buf
    let i := (← readArg slots index).toNat
    let some (updated, old) := IndexedBuffer.exchange live i (← liveAt slots elem) | return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! buf (.some (.buffer cap updated))).set! elem old, mem⟩
  | .swap buf left right => do
    let (cap, live) ← readBuffer slots buf
    let i := (← readArg slots left).toNat; let j := (← readArg slots right).toNat
    let some updated := IndexedBuffer.swap live i j | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (.buffer cap updated)), mem⟩
  | .releaseEmpty src => do
    let (count, capacity) ← match ← liveAt slots src with
      | .buffer cap live => pure (live.size, cap)
      | .indexed count cells => pure (count, cells.size)
      | _ => throw "reference: expected element storage"
    if count != 0 then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! src none, { mem with held := mem.held - capacity }⟩
  | .sinit dst capacity => do
    let cap := (← readArg slots capacity).toNat
    let (allowed, mem) := request policy mem cap
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.indexed 0 (Array.replicate cap none))), mem⟩
  | .scap dst arr => do
    let (_, cells) ← readIndexed slots arr
    return ⟨true, slots.set! dst (.some (.word cells.size.toUInt64)), mem⟩
  | .slen dst arr => do
    let (n, _) ← readIndexed slots arr
    return ⟨true, slots.set! dst (.some (.word n.toUInt64)), mem⟩
  | .shas arr index => do
    let (_, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    return ⟨cells[i]?.join.isSome, slots, mem⟩
  | .sput arr index elem => do
    let (n, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    let some none := cells[i]? | return ⟨false, slots, mem⟩
    let v ← liveAt slots elem
    let table := Value.indexed (n+1) (cells.set! i v)
    return ⟨true, (slots.set! elem none).set! arr table, mem⟩
  | .stake arr index elem => do
    let (n, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    let some v := cells[i]?.join | return ⟨false, slots, mem⟩
    let table := Value.indexed (n-1) (cells.set! i none)
    return ⟨true, (slots.set! arr table).set! elem v, mem⟩
  | .smove source fromIndex target toIndex => do
    let (srcCount, src) ← readIndexed slots source
    let (dstCount, dst) ← readIndexed slots target
    let i := (← readArg slots fromIndex).toNat
    let j := (← readArg slots toIndex).toNat
    let some v := src[i]?.join | return ⟨false, slots, mem⟩
    let some none := dst[j]? | return ⟨false, slots, mem⟩
    if source == target then
      let table := Value.indexed srcCount ((src.set! i none).set! j v)
      return ⟨true, slots.set! source table, mem⟩
    let oldTable := Value.indexed (srcCount-1) (src.set! i none)
    let newTable := Value.indexed (dstCount+1) (dst.set! j v)
    return ⟨true, (slots.set! source oldTable).set! target newTable, mem⟩
  | .hash .. | .equal .. | .compareKeys .. | .compareRefs .. => throw "reference: key derivation was not lowered"
  | .call .. => throw "reference: call requires a continuation"

/-- A call moves its arguments out of the caller, then restores exactly those
    slots on either ordinary return. The callee can change every passed slot. -/
def moveArgs (slots : Slots) (args : List Nat) : Slots :=
  args.foldl (fun s i => s.set! i none) slots

def restoreArgs (saved : Slots) (args : List Nat) (returned : Slots) : Slots :=
  args.zipIdx.foldl (fun (s : Slots) (i,j) => s.set! i returned[j]!) saved

end Reference

open Reference

private structure Frame where
  proc : CheckedProc
  pc : Nat
  slots : Slots

private structure Continuation where
  caller : Frame
  args : List Nat
  parents : List (Nat × ByteView)
  yes : Nat
  no : Nat

/-- Evaluate every window against the untouched caller. Retain full descriptors
    for the normal return, including repeated shared views of the same actual. -/
private def prepareCall (slots : Slots) (args : List Nat) (windows : List CallWindow) :
    Result (Option (Slots × List (Nat × ByteView))) := do
  let mut values := (args.map fun i => slots[i]!).toArray
  let mut parents := []
  for w in windows do
    let parent ← readByteView slots args[w.position]!
    let start := (← readArg slots w.start).toNat
    let count := (← readArg slots w.count).toNat
    let some child := parent.window start count | return none
    values := values.set! w.position (some (.byteView child))
    parents := (w.position, parent) :: parents
  return some (values, parents)

private def findProc (p : Checked) (name : String) : Result CheckedProc :=
  (p.procs.find? (·.decl.name == name)).elim (.error s!"unknown value procedure '{name}'") .ok

private def frame (p : CheckedProc) (args : Slots) : Frame :=
  ⟨p, 0, args ++ Array.replicate p.decl.locals.length none⟩

private inductive Stop where
  | returned (ok : Bool) (slots : Slots)
  | fault (message : String)

private def releaseFrame (f : Frame) (mem : Memory) :=
  f.slots.foldr (fun slot m => slot.elim m (fun v => release v m)) mem

/-- A single instruction budget covers all calls and backwards jumps. A call
    moves its actual slots into the callee, then restores their exit state on
    either edge; slots outside that argument list stay in the caller. A fault
    instead drops each live frame from the innermost to the outermost. -/
private def exec (p : Checked) (policy : RunPolicy) :
    Nat → Frame → List Continuation → Memory → Result (Stop × Memory)
  | 0, _, _, _ => throw "value execution exhausted its instruction fuel"
  | fuel+1, f, stack, mem => do
    let some instr := f.proc.code[f.pc]? | throw s!"reference: missing instruction at {f.pc}"
    match instr with
    | .fault =>
      let mem := stack.foldl (fun m k => releaseFrame k.caller m) (releaseFrame f mem)
      let loc := (f.proc.decl.body[f.pc]?.map (·.location)).getD f.proc.decl.location
      return (.fault s!"{loc}: fault in value procedure '{f.proc.decl.name}'", mem)
    | .ret ok =>
      match stack with
      | [] => return (.returned ok f.slots, mem)
      | k :: rest =>
        let returned := k.parents.foldl (fun s (i, view) => s.set! i (some (.byteView view))) f.slots
        let slots := restoreArgs k.caller.slots k.args returned
        exec p policy fuel { k.caller with pc := if ok then k.yes else k.no, slots } rest mem
    | .jump pc => exec p policy fuel { f with pc } stack mem
    | .step (.call name _ args windows) yes no =>
      let some (values, parents) ← prepareCall f.slots args windows |
        exec p policy fuel { f with pc := no } stack mem
      let callee ← findProc p name
      if callee.decl.foreignSymbol.isSome then
        throw s!"reference execution does not support trusted foreign leaf '{name}'"
      let saved := moveArgs f.slots args
      let k := Continuation.mk { f with slots := saved } args parents yes no
      exec p policy fuel (frame callee values) (k :: stack) mem
    | .step op yes no =>
      let e ← runOp policy f.slots mem op
      exec p policy fuel { f with pc := if e.ok then yes else no, slots := e.slots } stack e.mem

/-- Run a public entry on host values and return the external byte regions in input
    order (omitting words). A region outlives all callee frames, so preceding
    writes remain visible even if a later operation refuses or faults. -/
def runHostObserved (p : Checked) (name : String) (inputs : List HostInput)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result (RunReport × Array ByteArray) := do
  let p ← lowerKeys p name
  if let some foreign := p.procs.find? (·.decl.foreignSymbol.isSome) then
    throw s!"reference execution does not support trusted foreign leaf '{foreign.decl.name}'"
  let proc ← findProc p name
  let d := proc.decl
  let outputs ← d.hostEntryResults
  let inputsDecl := d.args.filter (·.live)
  unless inputsDecl.length == inputs.length do throw s!"value entry expects {inputsDecl.length} input(s)"
  let mut args := #[]
  let mut regions := #[]
  let mut remaining := inputs
  for slot in d.args do
    if slot.live then
      let input :: rest := remaining | throw "missing host input"
      remaining := rest
      match slot.ty, input with
      | .word, .word n => args := args.push (.some (.word n))
      | .bytes, .bytes data | .mutbytes, .mutbytes data =>
        args := args.push (.some (.byteView ⟨regions.size, 0, data.size⟩))
        regions := regions.push data
      | _, _ => throw s!"'{slot.name}': expected {slot.ty.spelling} host input"
    else args := args.push none
  let (stop, mem) ← exec p policy fuel (frame proc args) [] { regions }
  let (ok, words, fault) ← match stop with
    | .returned true slots => do
      let words ← outputs.mapM fun (s,i) => do return (s.name, ← readArg slots (.reg i))
      pure (true, words, none)
    | .returned false _ => pure (false, [], none)
    | .fault message => pure (false, [], some message)
  return (⟨ok, words, mem.attempts, mem.owners, mem.released, mem.held, fault⟩, mem.regions)

/-- Scalar entries retain the original word-only interface. -/
def runWordsObserved (p : Checked) (name : String) (inputs : List UInt64)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result RunReport := do
  let d := (← findProc p name).decl
  discard <| d.wordEntryResult
  let count := (d.args.filter (·.live)).length
  unless count == inputs.length do throw s!"value entry expects {count} word input(s)"
  return (← runHostObserved p name (inputs.map HostInput.word) fuel policy).1

def runWords (p : Checked) (name : String) (inputs : List UInt64) (fuel : Nat := 100000) :
    Result (Bool × Option UInt64) := do
  (← runWordsObserved p name inputs fuel).returned

/-- Materialize a checked unary initializer by executing its ordinary body for
    each index. Private initializers use their in-place word, not the host ABI. -/
def tabulateWords (p : Checked) (name : String) (count bits : Nat) : Result (Array UInt64) := do
  let root ← findProc p name
  let spec := root.decl.tabulate
  let source := ((spec.map (·.sourceName)).filter (!·.isEmpty)).getD name
  let loc := ((spec.map (·.location)).filter (!·.isEmpty)).getD root.decl.location
  let context := s!"{loc}: tabulate '{source}'"
  let validate := if spec.isSome then TableSpec.checkCount count else checkTableInitializer p root count
  validate.mapError fun message => s!"{context}: {message}"
  -- The native emitter already passes lowered code. A direct reference caller
  -- may still have source key instructions or unspecialized generic calls.
  let needsLowering := p.procs.any fun proc => proc.code.any fun
    | .step (.hash ..) .. | .step (.equal ..) .. | .step (.compareKeys ..) ..
    | .step (.call _ (_ :: _) _ _) .. => true
    | _ => false
  let (p, proc) ← if needsLowering then do
    let lowered ← lowerKeys p name
    pure (lowered, ← findProc lowered name)
  else pure (p, root)
  let start := frame proc #[none]
  let limit := 2 ^ min bits 64
  let mut values := Array.emptyWithCapacity count
  for i in [:count] do
    let result : Result UInt64 := do
      let f := { start with slots := start.slots.set! 0 (some (.word i.toUInt64)) }
      let (stop, _) ← exec p {} 100000 f [] {}
      match stop with
      | .fault message => throw message
      | .returned false _ => throw "initializer refused"
      | .returned true slots => readArg slots (.reg 0)
    let value ← result.mapError fun message => s!"{context}[{i}]: {message}"
    if value.toNat ≥ limit then
      throw s!"{context}[{i}]: value {value} does not fit in u{bits}"
    values := values.push value
  return values

end Vive.Values
