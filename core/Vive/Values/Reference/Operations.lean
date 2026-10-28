import Vive.Values.ByteLayout
import Vive.Values.Span
import Vive.Values.Compaction.Cursor
import Vive.Values.IndexedBuffer

/-! Primitive reference operations on slots and memory, including argument transfer. -/
namespace Vive.Values

/-- Reference allocator policy. maxElements bounds all live owner words plus
    buffer and indexed capacity. Attempt zero is the first nonempty allocation or growth.
    A denied operation takes its normal failure edge. -/
structure RunPolicy where
  maxElements : Nat := 1048576
  denyAttempt : Option Nat := none
  /-- The serial reference schedule can exercise the original, untouched dispatch failure. -/
  admitParallel : Bool := true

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
  | .compact _ cursor | .reference (.compact _ cursor) => return cursor.pending.size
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
partial def release (v : Value) (mem : Memory) : Memory :=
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
  | .sqrt p i => do return some (.fp p (IEEE.sqrt p (← readFloat slots p i)))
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
  | .joinStart => return ⟨policy.admitParallel, slots, mem⟩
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
      | .compact _ cursor | .reference (.compact _ cursor) => pure cursor.pending.toArray.toSubarray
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
  | .shrinkTo buf floor => do
    let (old, live) ← readBuffer slots buf
    let target := max live.size (← readArg slots floor).toNat
    if old ≤ target then return ⟨true, slots, mem⟩
    -- A relocating allocator may need the new prefix before releasing the old block.
    let (allowed, mem) := request policy mem target
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (.buffer target live)), { mem with held := mem.held - old }⟩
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
  | .copyWithin buf first stop dest => do
    let (cap, live) ← readBuffer slots buf
    let some updated := IndexedBuffer.copyWithin live (← readArg slots first).toNat
        (← readArg slots stop).toNat (← readArg slots dest).toNat | return ⟨false, slots, mem⟩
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
  | .smask dst arr start => do
    let (_, cells) ← readIndexed slots arr
    let bits := IndexedBuffer.occupiedMask cells (← readArg slots start).toNat
    return ⟨true, slots.set! dst (.some (.word bits)), mem⟩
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

/-- Exchanging one initialized element moves both complete values and leaves the
    allocation history and every other part of the machine memory unchanged. -/
theorem exchange_buffer_at (root : liveAt slots buf = .ok (.buffer cap cells))
    (atIndex : readArg slots index = .ok i) (incoming : liveAt slots elem = .ok item) :
    runOp policy slots mem (.exchange buf index elem) =
      match IndexedBuffer.exchange cells i.toNat item with
      | none => .ok ⟨false, slots, mem⟩
      | some (updated, old) => .ok ⟨true, (slots.set! buf (some (.buffer cap updated))).set! elem old, mem⟩ := by
  simp only [runOp,readBuffer,root,atIndex,incoming,bind,pure,Except.bind,Except.pure]
  cases h : IndexedBuffer.exchange cells i.toNat item with
  | none => rfl
  | some pair => cases pair; rfl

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

private def restoreArgsDirect (saved : Slots) (args : List Nat) (returned : Slots) : Slots :=
  go args 0 saved
where
  go : List Nat → Nat → Slots → Slots
    | [], _, s => s
    | i :: rest, j, s => go rest (j + 1) (s.set! i returned[j]!)

@[csimp] private theorem restoreArgs_eq_direct : restoreArgs = restoreArgsDirect := by
  funext saved args returned
  have go (xs : List Nat) (j : Nat) (s : Slots) :
      (xs.zipIdx j).foldl (fun (s : Slots) (i,k) => s.set! i returned[k]!) s =
        restoreArgsDirect.go returned xs j s := by
    induction xs generalizing j s with
    | nil => rfl
    | cons i rest ih => exact ih (j + 1) (s.set! i returned[j]!)
  exact go args 0 saved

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

private def gatherArgs (slots : Slots) (args : List Nat) : Slots :=
  (args.map (fun i => slots[i]!)).toArray

private def gatherArgsDirect (slots : Slots) (args : List Nat) : Slots :=
  args.foldl (fun out i => out.push slots[i]!) (Array.emptyWithCapacity args.length)

@[csimp] private theorem gatherArgs_eq_direct : gatherArgs = gatherArgsDirect := by
  funext slots args
  unfold gatherArgs gatherArgsDirect
  rw [← List.foldl_map (f := fun i => slots[i]!) (g := Array.push), List.foldl_push]
  simp [Array.emptyWithCapacity]

/-- Evaluate windows against the untouched caller and retain every parent
    descriptor for restoration on either ordinary callee return. -/
def Reference.prepareCall (slots : Slots) (args : List Nat) (windows : List CallWindow) :=
  prepareWindows slots args windows (gatherArgs slots args) []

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

private theorem new_owner_frame (raw : newOwner policy s mem d n init = .ok out) :
    out.slots = s ∨ ∃ value, out.slots = s.set! d value := by
  unfold newOwner at raw
  cases got : request policy mem n with
  | mk allowed fresh =>
    cases allowed <;> simp [got,pure,Except.pure] at raw
    · cases raw; exact Or.inl rfl
    · cases made : init () <;> simp [made,bind,Except.bind] at raw
      subst out
      exact Or.inr ⟨_,rfl⟩

theorem Reference.from_words_frame (raw : runOp policy s mem (.fromWords d items) = .ok out) :
    out.slots = s ∨ ∃ value, out.slots = s.set! d value :=
  new_owner_frame (policy := policy) (mem := mem) (n := items.length)
    (init := fun _ => items.toArray.mapM (readArg s)) raw

private theorem new_owner_size (raw : newOwner policy s mem d n init = .ok out) : out.slots.size = s.size := by
  rcases new_owner_frame raw with same | ⟨v, same⟩ <;> simp [same, Array.set!_eq_setIfInBounds]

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
    actual.size = args.length := by simpa [gatherArgs] using (prepared_frame windows done).1

/-- A plain actual keeps its complete value on entry and has no window
    parent to restore at its formal position. -/
theorem Reference.prepare_plain (done : prepareCall s args windows = .ok (some (actual,kept)))
    (plain : ∀ w ∈ windows, w.position ≠ j) :
    actual[j]? = (args.map (fun i => s[i]!)).toArray[j]? ∧ ∀ pair ∈ kept, pair.1 ≠ j :=
  (prepared_frame windows done).2 j plain (by simp)

private theorem view_slot {slots : Slots} (h : readByteView slots i = .ok v) :
    slots[i]! = some (.byteView v) := by
  obtain ⟨value,live,done⟩ := bind_ok h
  cases value <;> try contradiction
  case byteView other =>
    cases done
    rw [Array.getElem!_eq_getD,Array.getD_eq_getD_getElem?]
    cases slot : slots[i]? with
    | none => simp [liveAt,slot] at live
    | some entry =>
      cases entry with
      | none => simp [liveAt,slot] at live
      | some value =>
        simp [liveAt,slot] at live
        simpa using live

/-- Child window descriptors may differ on entry. Every saved parent for one
    position is read from the untouched caller, even if views are repeated. -/
private theorem projected_actual {slots : Slots} {args : List Nat} {i j : Nat}
    (arg : args[j]? = some i) (windows : List CallWindow) :
    ∀ {initial parents actual kept}, prepareWindows slots args windows initial parents = .ok (some (actual,kept)) →
    (initial[j]? = some slots[i]! ∨ ∃ v, (j,v) ∈ parents) →
    (∀ v, (j,v) ∈ parents → some (.byteView v) = slots[i]!) →
    (actual[j]? = some slots[i]! ∨ ∃ v, (j,v) ∈ kept) ∧
      ∀ v, (j,v) ∈ kept → some (.byteView v) = slots[i]! := by
  induction windows with
  | nil => intro _ _ _ _ done atSlot parents; cases done; exact ⟨atSlot,parents⟩
  | cons w ws ih =>
    intro initial parents actual kept done atSlot saved
    obtain ⟨parent,read,next⟩ := bind_ok done
    obtain ⟨a,_,next⟩ := bind_ok next
    obtain ⟨n,_,next⟩ := bind_ok next
    cases narrowed : parent.window a.toNat n.toNat with
    | none => simp [narrowed,pure,Except.pure] at next
    | some child =>
      have step : prepareWindows slots args ws (initial.set! w.position (some (.byteView child)))
          ((w.position,parent)::parents) = .ok (some (actual,kept)) := by simpa [narrowed] using next
      apply ih step
      · by_cases same : w.position = j
        · right; exact ⟨parent,by simp [same]⟩
        · rcases atSlot with eq | ⟨v,member⟩
          · left; simpa [Array.set!_eq_setIfInBounds,same] using eq
          · right; exact ⟨v,List.mem_cons_of_mem _ member⟩
      · intro v member
        rcases List.mem_cons.mp member with pair | member
        · obtain ⟨pos,view⟩ := Prod.mk.inj pair
          have atArg : args[w.position]! = i := by
            rw [← pos,List.getElem!_eq_getElem?_getD,arg]; rfl
          rw [atArg] at read
          simpa [view] using (view_slot read).symm
        · exact saved v member

theorem Reference.prepare_projection (done : prepareCall s args windows = .ok (some (actual,parents)))
    (pair : (i,j) ∈ args.zipIdx) :
    (actual[j]? = some s[i]! ∨ ∃ v, (j,v) ∈ parents) ∧ ∀ v, (j,v) ∈ parents → some (.byteView v) = s[i]! := by
  have atArg := List.mem_zipIdx_iff_getElem?.mp pair
  apply projected_actual atArg windows done _ (by simp)
  left; simp [gatherArgs,List.getElem?_toArray,List.getElem?_map, atArg]

theorem Reference.moveArgs_size (s : Slots) (args : List Nat) : (moveArgs s args).size = s.size :=
  clear_size args s

theorem Reference.restoreArgs_size (s : Slots) (args : List Nat) (returned : Slots) :
    (restoreArgs s args returned).size = s.size :=
  fold_size (fun s p => by cases p; simp [Array.set!_eq_setIfInBounds]) args.zipIdx s

end Vive.Values
