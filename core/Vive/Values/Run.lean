import Vive.Values.KeyLower
import Vive.Values.Span
import Vive.Values.Compaction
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
  | word (n : UInt64) | span (words : Subarray UInt64) | bytes (data : ByteArray) | mutbytes (data : ByteArray)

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
  /-- Model-only identity: no production arena and no interpretation of T bytes. -/
  | opaque (typeIdentity : String) (token : Nat)
  | fp (p : IEEE.Precision) (bits : IEEE.Raw p)
  | owner (id : Nat) (cells : Array UInt64)
  | span (cells : Subarray UInt64)
  | byteView (view : ByteView)
  | slice (cells : Array Value) (start stop : Nat)
  | reference (target : Value)
  | record (fields : List Value)
  | buffer (capacity : Nat) (live : Array Value)
  | compact (capacity : Nat) (state : Compaction Value)
  | indexed (count : Nat) (cells : Array (Option Value))
  deriving Inhabited

abbrev Slots := Array (Option Value)

def liveAt (slots : Slots) (i : Nat) : Result Value :=
  match slots[i]?.join with
  | some value => .ok value
  | none => throw s!"reference: vacant slot {i}"

def readArg (slots : Slots) : Arg → Result UInt64
  | .lit n => pure n
  | .reg i => do
    let .word n ← liveAt slots i | throw "reference: expected word"
    return n

private def readBuffer (slots : Slots) (i : Nat) : Result (Nat × Array Value) := do
  match ← liveAt slots i with
  | .buffer cap live | .reference (.buffer cap live) => return (cap, live)
  | _ => throw "reference: expected buffer"

private def readCompact (slots : Slots) (i : Nat) : Result (Nat × Compaction Value) := do
  let .compact cap state ← liveAt slots i | throw "reference: expected compaction cursor"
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
  hostReleased : Array (String × Nat) := #[]

def readLength (slots : Slots) (_mem : Memory) (i : Nat) : Result Nat := do
  match ← liveAt slots i with
  | .owner _ cells | .reference (.owner _ cells) => return cells.size
  | .span cells => return cells.size
  | .slice _ start stop => return stop - start
  | .byteView view => return view.length
  | .buffer _ cells | .reference (.buffer _ cells) => return cells.size
  | _ => throw "reference: expected owned storage"

def readByteView (slots : Slots) (i : Nat) : Result ByteView := do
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
  | .word _ | .fp .. | .span _ | .byteView _ | .reference _ | .slice .. => mem
  | .opaque identity token => { mem with hostReleased := mem.hostReleased.push (identity, token) }
  | .owner id cells => { mem with held := mem.held - cells.size, released := mem.released.push id }
  | .record fields => fields.foldr release mem
  | .buffer cap elems => elems.foldr release { mem with held := mem.held - cap }
  | .compact cap c => c.contents.foldr release { mem with held := mem.held - cap }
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

def ByteView.wordAt (view : ByteView) (mem : Memory) (i : Nat) (layout : ByteLayout) :
    UInt64 := Id.run do
  let data := mem.regions[view.region]!
  let start := view.start + i
  let mut value := data[start]!.toUInt64 <<< (layout.shiftAt 0).toUInt64
  for lane in [1:layout.bytes] do
    value := value ||| (data[start+lane]!.toUInt64 <<< (layout.shiftAt lane).toUInt64)
  return value

private def readFloat (slots : Slots) (p : IEEE.Precision) (i : Nat) : Result (IEEE.Raw p) := do
  let .fp q bits ← liveAt slots i | throw s!"reference: expected {p.spelling} at slot {i}"
  if same : q = p then return same ▸ bits
  throw s!"reference: expected {p.spelling} at slot {i}"

def scalarResult (slots : Slots) : ScalarInstr → Result (Option Value)
  | .fromBits p a => do
    let n ← readArg slots a
    if n.toNat < 2^p.width then return some (.fp p (BitVec.ofNat p.width n.toNat))
    return none
  | .bits p i => do return some (.word (← readFloat slots p i).toNat.toUInt64)
  | .ofWord p a => do return some (.fp p (IEEE.ofWord p (← readArg slots a)))
  | .convert p q i => do return some (.fp q (IEEE.convert p q (← readFloat slots p i)))
  | .neg p i => do return some (.fp p (IEEE.negate p (← readFloat slots p i)))
  | .binary p op i j => do return some (.fp p (op.apply p (← readFloat slots p i) (← readFloat slots p j)))
  | .fma p i j k => do
    return some (.fp p (IEEE.fma p (← readFloat slots p i) (← readFloat slots p j) (← readFloat slots p k)))

def runOp (policy : RunPolicy) (slots : Slots) (mem : Memory) : Op → Result Effect
  | .scalar dst op => do
    match ← scalarResult slots op with
    | some v => return ⟨true, slots.set! dst (some v), mem⟩
    | none => return ⟨false, slots, mem⟩
  | .set dst a => do return ⟨true, slots.set! dst (.some (.word (← readArg slots a))), mem⟩
  | .countZeros side dst a => do
    return ⟨true, slots.set! dst (some (.word (side.count (← readArg slots a)))), mem⟩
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
    return ⟨true, slots.set! dst (.some (.word (view.wordAt mem i layout))), mem⟩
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
  | .openSlice dst source start count => do
    let cells ← match ← liveAt slots source with
      | .buffer _ values | .reference (.buffer _ values) => pure values.toSubarray
      | .slice values lo hi => pure (values.toSubarray lo hi)
      | _ => throw "reference: expected elements for a slice"
    let first := (← readArg slots start).toNat
    let size := (← readArg slots count).toNat
    let some view := Span.project cells first size | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (some (.slice view.array view.start view.stop)), mem⟩
  | .borrowLocal dst source => do
    return ⟨true, slots.set! dst (.some (.reference (← liveAt slots source))), mem⟩
  | .compactOpen dst src start => do
    let (cap, cells) ← readBuffer slots src
    let position := (← readArg slots start).toNat
    if position > cells.size then return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! src none).set! dst (some (.compact cap (.startAt cells position))), mem⟩
  | .compactClose dst src => do
    let (cap, c) ← readCompact slots src
    let some cells := c.close | return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! src none).set! dst (some (.buffer cap cells)), mem⟩
  | .compactNext cursor dst => do
    let (cap, c) ← readCompact slots cursor
    let some (v, updated) := c.next | return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! cursor (some (.compact cap updated))).set! dst (some v), mem⟩
  | .compactNextBack cursor dst => do
    let (cap, c) ← readCompact slots cursor
    let some (v, updated) := c.nextBack | return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! cursor (some (.compact cap updated))).set! dst (some v), mem⟩
  | .compactKeep cursor src => do
    let (cap, c) ← readCompact slots cursor
    let some updated := c.keep (← liveAt slots src) | return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! cursor (some (.compact cap updated))).set! src none, mem⟩
  | .compactLast dst cursor => do
    let (_, c) ← readCompact slots cursor
    let some last := c.kept.back? | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (some (.reference last)), mem⟩
  | .borrowCell dst store index => do
    let i := (← readArg slots index).toNat
    let value ← match ← liveAt slots store with
      | .buffer _ cells | .reference (.buffer _ cells) => pure cells[i]?
      | .slice cells lo hi => pure (cells.toSubarray lo hi)[i]?
      | .indexed _ cells | .reference (.indexed _ cells) => pure (cells[i]?.join)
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
  | .sfind dst arr start limit => do
    let (_, cells) ← readIndexed slots arr
    let i := IndexedBuffer.findOccupied cells (← readArg slots start).toNat (← readArg slots limit).toNat
    return ⟨true, slots.set! dst (.some (.word i.toUInt64)), mem⟩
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
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => throw "reference: key derivation was not lowered"
  | .call .. => throw "reference: call requires a continuation"

/-- Opening changes custody and metadata only. A refused position preserves
    the complete incoming frame and allocator state. -/
theorem compactOpen_at (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (src dst cap : Nat) (cells : Array Value) (start : Arg) (position : UInt64)
    (live : liveAt slots src = .ok (.buffer cap cells))
    (read : readArg slots start = .ok position) :
    runOp policy slots mem (.compactOpen dst src start) =
      if position.toNat ≤ cells.size then
        .ok ⟨true, (slots.set! src none).set! dst
          (some (.compact cap (.startAt cells position.toNat))), mem⟩
      else .ok ⟨false, slots, mem⟩ := by
  have buffer : readBuffer slots src = .ok (cap, cells) := by
    simp [readBuffer, live, bind, Except.bind, pure, Except.pure]
  by_cases inside : position.toNat ≤ cells.size
  · simp [runOp, buffer, read, inside, Nat.not_lt_of_ge inside, bind, Except.bind, pure, Except.pure]
  · simp [runOp, buffer, read, inside, Nat.lt_of_not_ge inside, bind, Except.bind, pure, Except.pure]

theorem literalByteLoad (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (pos dst : Nat) (view : ByteView) (live : liveAt slots pos = .ok (.byteView view))
    (layout : ByteLayout) (offset : UInt64) :
    ∃ value : UInt64, runOp policy slots mem (.byteLoad dst pos (.lit offset) layout) =
      if offset.toNat + layout.bytes ≤ view.length then
        .ok ⟨true, slots.set! dst (.some (.word value)), mem⟩ else .ok ⟨false, slots, mem⟩ := by
  refine ⟨view.wordAt mem offset.toNat layout, ?_⟩
  have source : readByteView slots pos = .ok view := by
    simp [readByteView, live, bind, Except.bind, pure, Except.pure]
  by_cases fits : offset.toNat + layout.bytes ≤ view.length
  · simp [runOp, source, readArg, fits, Nat.not_lt_of_ge fits, bind, Except.bind, pure, Except.pure]
  · simp [runOp, source, readArg, fits, Nat.lt_of_not_ge fits, bind, Except.bind, pure, Except.pure]

/-- A failed constant extent takes the ordinary refusal with the incoming
    slots and memory. In particular, an earlier write remains observable. -/
theorem literalByteRefusal (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (pos dst : Nat) (view : ByteView) (live : liveAt slots pos = .ok (.byteView view))
    (layout : ByteLayout) (offset len : UInt64) (length : view.length = len.toNat)
    (short : ¬ ∃ stop, layout.literalEnd? offset = some stop ∧ stop ≤ len) :
    runOp policy slots mem (.byteLoad dst pos (.lit offset) layout) = .ok ⟨false, slots, mem⟩ ∧
    ∀ arg value, readArg slots arg = .ok value →
      runOp policy slots mem (.byteStore pos (.lit offset) arg layout) = .ok ⟨false, slots, mem⟩ := by
  have past : view.length < offset.toNat + layout.bytes := by
    rw [length]
    exact Nat.lt_of_not_ge (fun fits => short ((layout.literalEnd?_fits offset len).2 fits))
  have source : readByteView slots pos = .ok view := by
    simp [readByteView, live, bind, Except.bind, pure, Except.pure]
  have index : readArg slots (.lit offset) = .ok offset := rfl
  constructor
  · simp [runOp, source, index, bind, Except.bind, pure, Except.pure, past]
  · intro arg value read
    simp [runOp, source, index, read, bind, Except.bind, pure, Except.pure, past]

/-- A call moves its arguments out of the caller, then restores exactly those
    slots on either ordinary return. The callee can change every passed slot. -/
def moveArgs (slots : Slots) (args : List Nat) : Slots :=
  args.foldl (fun s i => s.set! i none) slots

def restoreArgs (saved : Slots) (args : List Nat) (returned : Slots) : Slots :=
  args.zipIdx.foldl (fun (s : Slots) (i,j) => s.set! i returned[j]!) saved

end Reference

open Reference

private def prepareWindows (slots : Slots) (args : List Nat) :
    List CallWindow → Slots → List (Nat × ByteView) → Result (Option (Slots × List (Nat × ByteView)))
  | [], values, parents => pure (some (values,parents))
  | w :: ws, values, parents => do
    let parent ← readByteView slots args[w.position]!
    let start := (← readArg slots w.start).toNat
    let count := (← readArg slots w.count).toNat
    let some child := parent.window start count | return none
    prepareWindows slots args ws (values.set! w.position (some (.byteView child))) ((w.position,parent)::parents)

/-- Evaluate windows against the untouched caller and retain every parent
    descriptor for restoration on either ordinary callee return. -/
def Reference.prepareCall (slots : Slots) (args : List Nat) (windows : List CallWindow) :=
  prepareWindows slots args windows (args.map (fun i => slots[i]!)).toArray []

theorem Reference.prepare_empty (s : Slots) (args : List Nat) :
    prepareCall s args [] = .ok (some ((args.map (fun i => s[i]!)).toArray,[])) := rfl

def Reference.restoreParents (views : List (Nat × ByteView)) (returned : Slots) : Slots :=
  views.foldl (fun s (i,view) => s.set! i (some (.byteView view))) returned

def Reference.entrySlots (p : CheckedProc) (args : Slots) : Slots :=
  args ++ Array.replicate p.decl.locals.length none

theorem Reference.bind_ok {v : Result α} {f : α → Result β} (h : (v >>= f) = .ok y) :
    ∃ x, v = .ok x ∧ f x = .ok y := by
  cases v with
  | error => contradiction
  | ok x => exact ⟨x,rfl,h⟩

theorem Reference.alloc_frame (raw : runOp policy s mem (.alloc d size) = .ok out) :
    ∃ n, readArg s size = .ok n ∧
      ((out.ok = false ∧ out.slots = s) ∨
       (out.ok = true ∧ ∃ id, out.slots = s.set! d (some (.owner id (Array.replicate n.toNat 0))))) := by
  obtain ⟨n,read,done⟩ := bind_ok raw
  refine ⟨n,read,?_⟩
  unfold newOwner at done
  cases allowance : request policy mem n.toNat with
  | mk allowed fresh =>
    cases allowed <;> simp [allowance,bind,Except.bind,pure,Except.pure] at done <;> subst out
    · exact Or.inl ⟨rfl,rfl⟩
    · exact Or.inr ⟨rfl,_,rfl⟩

private theorem fold_size {f : Slots → α → Slots} (fixed : ∀ s a, (f s a).size = s.size)
    (xs : List α) (s : Slots) : (xs.foldl f s).size = s.size := by
  induction xs generalizing s with
  | nil => rfl
  | cons a rest ih => exact (ih _).trans (fixed s a)

private theorem new_owner_size (raw : newOwner policy s mem d n init = .ok out) : out.slots.size = s.size := by
  unfold newOwner at raw
  cases got : request policy mem n with
  | mk allowed fresh =>
    cases allowed <;> simp [got,pure,Except.pure] at raw
    · cases raw; rfl
    · cases made : init () <;> simp [made,bind,Except.bind] at raw
      subst out
      simp [Array.set!_eq_setIfInBounds]

private theorem clear_size (xs : List Nat) (s : Slots) :
    (xs.foldl (fun s i => s.set! i none) s).size = s.size :=
  fold_size (fun s a => by simp [Array.set!_eq_setIfInBounds]) xs s

private theorem fields_size (xs : List (Nat × Value)) (s : Slots) :
    (xs.foldl (fun (s : Slots) (i,v) => s.set! i v) s).size = s.size :=
  fold_size (fun s a => by cases a; simp [Array.set!_eq_setIfInBounds]) xs s

private theorem size_set (s : Slots) (d : Nat) (v : Option Value) : (s.set! d v).size = s.size := by
  simp [Array.set!_eq_setIfInBounds]

@[irreducible] private def Sized (s : Slots) (action : Result Effect) :=
  ∀ out, action = .ok out → out.slots.size = s.size

private theorem sized_bind {v : Result α} {f : α → Result Effect} :
    Sized s (v >>= f) ↔ ∀ x, v = .ok x → Sized s (f x) := by
  cases v <;> simp [Sized,bind,Except.bind]

private theorem sized_pure (out : Effect) : Sized s (pure out) ↔ out.slots.size = s.size := by
  simp [Sized,pure,Except.pure]

private theorem sized_throw (msg : String) : Sized s (throw msg) := by simp [Sized,throw]

set_option maxHeartbeats 1000000 in
theorem Reference.run_size (raw : runOp policy s mem op = .ok out) : out.slots.size = s.size := by
  suffices fit : Sized s (runOp policy s mem op) by
    unfold Sized at fit
    exact fit out raw
  cases op
  case alloc d size =>
    simp only [runOp,sized_bind]
    intro n _
    unfold Sized
    intro out actual
    exact new_owner_size (policy := policy) (mem := mem) (d := d) (n := n.toNat)
      (init := fun _ => pure (Array.replicate n.toNat 0)) actual
  case fromWords d items =>
    unfold Sized
    intro out actual
    exact new_owner_size (policy := policy) (mem := mem) (d := d) (n := items.length)
      (init := fun _ => items.toArray.mapM (readArg s)) actual
  all_goals simp only [runOp,sized_bind,sized_pure,sized_throw]
  all_goals
    iterate 7
      all_goals try intros
      all_goals try simp only [sized_bind,sized_pure,sized_throw,size_set,clear_size,fields_size]
      all_goals try split
  all_goals try solve | simp only [sized_bind,sized_pure,sized_throw,size_set,clear_size,fields_size]

private theorem prepared_frame {slots : Slots} {args : List Nat} (windows : List CallWindow) :
    ∀ {initial parents actual kept}, prepareWindows slots args windows initial parents = .ok (some (actual,kept)) →
    actual.size = initial.size ∧ ∀ j, (∀ w ∈ windows, w.position ≠ j) → (∀ pair ∈ parents, pair.1 ≠ j) →
      actual[j]? = initial[j]? ∧ ∀ pair ∈ kept, pair.1 ≠ j := by
  induction windows with
  | nil => intro _ _ _ _ done; cases done; exact ⟨rfl,fun _ _ outside => ⟨rfl,outside⟩⟩
  | cons w ws ih =>
    intro initial parents actual kept done
    obtain ⟨parent,_,next⟩ := bind_ok done
    obtain ⟨a,_,next⟩ := bind_ok next
    obtain ⟨n,_,next⟩ := bind_ok next
    cases narrowed : parent.window a.toNat n.toNat with
    | none => simp [narrowed,pure,Except.pure] at next
    | some child =>
      have step : prepareWindows slots args ws (initial.set! w.position (some (.byteView child)))
          ((w.position,parent)::parents) = .ok (some (actual,kept)) := by simpa [narrowed] using next
      obtain ⟨size,stable⟩ := ih step
      refine ⟨by simpa [Array.set!_eq_setIfInBounds] using size,?_⟩
      intro j plain outside
      have different := plain w (by simp)
      have unchanged := stable j (fun v h => plain v (List.mem_cons_of_mem _ h)) (by
        intro pair member
        rcases List.mem_cons.mp member with rfl | h
        · exact different
        · exact outside pair h)
      simpa [Array.set!_eq_setIfInBounds,different] using unchanged

theorem Reference.prepare_size (done : prepareCall s args windows = .ok (some (actual,kept))) :
    actual.size = args.length := by simpa using (prepared_frame windows done).1

/-- A plain actual keeps its complete value on entry and has no window
    parent to restore at its formal position. -/
theorem Reference.prepare_plain (done : prepareCall s args windows = .ok (some (actual,kept)))
    (plain : ∀ w ∈ windows, w.position ≠ j) :
    actual[j]? = (args.map (fun i => s[i]!)).toArray[j]? ∧ ∀ pair ∈ kept, pair.1 ≠ j :=
  (prepared_frame windows done).2 j plain (by simp)

theorem Reference.moveArgs_size (s : Slots) (args : List Nat) : (moveArgs s args).size = s.size :=
  clear_size args s

theorem Reference.restoreArgs_size (s : Slots) (args : List Nat) (returned : Slots) :
    (restoreArgs s args returned).size = s.size :=
  fold_size (fun s p => by cases p; simp [Array.set!_eq_setIfInBounds]) args.zipIdx s

namespace Reference.Machine

structure Frame where
  proc : CheckedProc
  pc : Nat
  slots : Slots

structure Continuation where
  caller : Frame
  args : List Nat
  parents : List (Nat × ByteView)
  yes : Nat
  no : Nat

def findProc (p : Checked) (name : String) : Result CheckedProc :=
  match p.procs.find? (·.decl.name == name) with
  | some proc => .ok proc
  | none => throw s!"unknown value procedure '{name}'"

def frame (p : CheckedProc) (args : Slots) : Frame :=
  ⟨p, 0, entrySlots p args⟩

inductive Stop where
  | returned (ok : Bool) (slots : Slots)
  | fault (message : String)

private def releaseFrame (f : Frame) (mem : Memory) :=
  f.slots.foldr (fun slot m => slot.elim m (fun v => release v m)) mem

inductive Next where
  | stop (out : Stop) (mem : Memory)
  | next (frame : Frame) (stack : List Continuation) (mem : Memory)

/-- One actual machine instruction. The interpreter and the history proof
    use this same successor, including return writes and fault cleanup. -/
@[inline] def advance (p : Checked) (policy : RunPolicy) (f : Frame)
    (stack : List Continuation) (mem : Memory) : Result Next := do
  let some instr := f.proc.code[f.pc]? | throw s!"reference: missing instruction at {f.pc}"
  match instr with
  | .fault =>
    let mem := stack.foldl (fun m k => releaseFrame k.caller m) (releaseFrame f mem)
    let loc := (f.proc.decl.body[f.pc]?.map (·.location)).getD f.proc.decl.location
    return .stop (.fault s!"{loc}: fault in value procedure '{f.proc.decl.name}'") mem
  | .ret ok =>
    match stack with
    | [] => return .stop (.returned ok f.slots) mem
    | k :: rest =>
      let slots := restoreArgs k.caller.slots k.args (restoreParents k.parents f.slots)
      return .next { k.caller with pc := if ok then k.yes else k.no, slots } rest mem
  | .jump pc => return .next { f with pc } stack mem
  | .step (.call name _ args windows) yes no =>
    let some (values, parents) ← prepareCall f.slots args windows | return .next { f with pc := no } stack mem
    let callee ← findProc p name
    if callee.decl.foreignSymbol.isSome then
      throw s!"reference execution does not support trusted foreign leaf '{name}'"
    let saved := moveArgs f.slots args
    let k := Continuation.mk { f with slots := saved } args parents yes no
    return .next (frame callee values) (k :: stack) mem
  | .step op yes no =>
    let e ← runOp policy f.slots mem op
    return .next { f with pc := if e.ok then yes else no, slots := e.slots } stack e.mem

def exec (p : Checked) (policy : RunPolicy) :
    Nat → Frame → List Continuation → Memory → Result (Stop × Memory)
  | 0, _, _, _ => throw "value execution exhausted its instruction fuel"
  | fuel+1, f, stack, mem => do
    match ← advance p policy f stack mem with
    | .stop out final => return (out,final)
    | .next next rest final => exec p policy fuel next rest final

end Reference.Machine

open Reference.Machine

structure OpaqueRunReport where
  ok : Bool
  slots : Reference.Slots
  dropped : Array (String × Nat)
  allocationsAttempted : Nat
  elementsHeld : Nat

/-- Privileged typed model entry. Values are logical custody witnesses supplied
    by an offline harness, not raw host pointers or serializable Rust payloads. -/
def runOpaqueObserved (p : Checked) (name : String) (inputs : Reference.Slots)
    (fuel : Nat := 100000) (policy : RunPolicy := {}) : Result OpaqueRunReport := do
  let p ← lowerKeys p name
  if let some foreign := p.procs.find? (·.decl.foreignSymbol.isSome) then
    throw s!"opaque reference execution does not support foreign leaf '{foreign.decl.name}'"
  if (← p.faultingProcs).contains name then throw "opaque reference profile rejects reachable Fault"
  let proc ← findProc p name
  unless inputs.size == proc.decl.args.length do throw "opaque reference entry arity mismatch"
  for (slot, i) in proc.decl.args.zipIdx do
    unless inputs[i]!.isSome == slot.live do throw s!"opaque reference entry occupancy mismatch at {slot.name}"
  let (stop, mem) ← exec p policy fuel (frame proc inputs) [] {}
  match stop with
  | .returned ok slots => return ⟨ok, slots, mem.hostReleased, mem.attempts, mem.held⟩
  | .fault message => throw message

/-- Run a public entry on host values and return the external byte regions in input
    order (omitting scalar words and word spans). A region outlives all callee frames, so preceding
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
      | .span, .span words => args := args.push (.some (.span words))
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
  let p ← lowerKeys p name (keepConcrete := true)
  let proc ← findProc p name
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
