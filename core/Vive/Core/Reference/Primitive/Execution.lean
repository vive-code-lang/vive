-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.CopyBytes.Writes
import Vive.Core.Reference.Loans
import Vive.Core.Span.Project
import Vive.IEEE
import Vive.IEEE.Ambient.Integer

/-! Execute one primitive instruction and return its ordinary edge, slots and memory. -/
namespace Vive.Core.Reference

/-- Truncate the mathematical value before testing the declared interval. -/
def truncate? (p : IEEE.Precision) (d : IntDomain) (x : IEEE.Raw p) : Option UInt64 := do
  let n ← IEEE.Ambient.integral (IEEE.decode p x)
  guard (d.contains n)
  return intWord n

def scalarResult (slots : Slots) : ScalarInstr → Result (Option Value)
  | .integer op a b => do
    let n := op.eval (← readInteger slots a) (← readInteger slots b)
    return n.map (integerValue op.dst)
  | .copy src => do return some (← liveAt slots src)
  | .project src path => return some (← readPlace slots src path)
  | .tag src borrowed => return some (.word (← variantAt slots src borrowed).1.toUInt64)
  | .boolSet b => return some (.word (if b then 1 else 0))
  | .boolXor a b => do
    let x ← readArg slots (.reg a)
    let y ← readArg slots (.reg b)
    return some (.word (if x != y then 1 else 0))
  | .wordOfBool src => do return some (.word (← readArg slots (.reg src)))
  | .octetOfWord a => do
    let w ← readArg slots a
    return if w.toNat < 256 then some (.octet w.toUInt8) else none
  | .wordOfOctet i => do
    let .octet b ← liveAt slots i | throw "reference: expected u8"
    return some (.word b.toUInt64)
  | .fromBits p a => do
    let n ← readArg slots a
    if n.toNat < 2^p.width then return some (.fp p (BitVec.ofNat p.width n.toNat))
    return none
  | .bits p i => do return some (.word (← readFloat slots p i).toNat.toUInt64)
  | .ofInt p r a => do return some (.fp p (IEEE.ofInt p (r.decode (← readInteger slots a))))
  | .toInt p d src => do return (truncate? p d (← readFloat slots p src)).map (integerValue d)
  | .convert p q i => do return some (.fp q (IEEE.convert p q (← readFloat slots p i)))
  | .neg p i => do return some (.fp p (IEEE.negate p (← readFloat slots p i)))
  | .sqrt p i => do return some (.fp p (IEEE.sqrt p (← readFloat slots p i)))
  | .binary p op i j => do return some (.fp p (op.apply p (← readFloat slots p i) (← readFloat slots p j)))
  | .fma p i j k => do
    return some (.fp p (IEEE.fma p (← readFloat slots p i) (← readFloat slots p j) (← readFloat slots p k)))

def Value.growth : Value → Option (Nat × (Nat → Value))
  | .buffer cap live => some (cap, fun n => .buffer n live)
  | .owner id cells => some (cells.size, fun n => .owner id (IndexedBuffer.extend cells n 0))
  | .indexed count cells => some (cells.size, fun n => .indexed count (IndexedBuffer.extend cells n none))
  | _ => none

def newOwner (policy : RunPolicy) (slots : Slots) (mem : Memory) (dst size : Nat)
    (initial : Unit → Result (Array UInt64)) : Result Effect := do
  let (allowed, mem) := Reference.request policy mem size
  if !allowed then return ⟨false, slots, mem⟩
  let v := Value.owner mem.owners (← initial ())
  return ⟨true, slots.set! dst v, { mem with owners := mem.owners + 1 }⟩

/-- References to an arena name a single memory entry, even in distinct worker frames. -/
def arena (slots : Slots) (place : Nat) : Result Nat := do
  match ← liveAt slots place with
  | .opaque _ id | .reference (.opaque _ id) => return id
  | _ => throw "reference: expected a destination arena"

def destinationOp (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (op : DestinationOp Nat Arg) : Result Effect := do
  match op with
  | .prepare dst size =>
    let n := (← readArg slots size).toNat
    let (allowed,mem) := Reference.request policy mem n
    if !allowed then return ⟨false,slots,mem⟩
    let id := mem.nextArena
    let arenas := mem.arenas.insert id (Array.replicate n .vacant)
    return ⟨true,slots.set! dst (.some (.opaque "destinations" id)),{mem with nextArena := id+1, arenas}⟩
  | .claim dst view index =>
    let id ← arena slots view
    let i ← readArg slots index
    let some held := Destination.claim? mem.arenas[id]! i.toNat | return ⟨false,slots,mem⟩
    return ⟨true,slots.set! dst (.some (.word i)),{mem with arenas := mem.arenas.insert id held}⟩
  | .fill view ticket item =>
    let id ← arena slots view
    let i ← readArg slots (.reg ticket)
    let cells := Destination.settle mem.arenas[id]! i.toNat (← liveAt slots item)
    return ⟨true,(slots.set! ticket none).set! item none,{mem with arenas := mem.arenas.insert id cells}⟩
  | .cancel view ticket =>
    let id ← arena slots view
    let i ← readArg slots (.reg ticket)
    let cells := Destination.settle mem.arenas[id]! i.toNat none
    return ⟨true,slots.set! ticket none,{mem with arenas := mem.arenas.insert id cells}⟩
  | .finish dst src =>
    let id ← arena slots src
    let cells := Destination.finish mem.arenas[id]!
    let count := cells.foldl (fun n v => if v.isSome then n+1 else n) 0
    let result := Value.indexed count cells
    return ⟨true,(slots.set! src none).set! dst result,{mem with arenas := mem.arenas.erase id}⟩

private abbrev Cells := Array (Destination.Cell Value)

/-- Release an existing array inside the map before editing it. -/
@[inline] private def writeArena (m : Memory) (id : Nat) (f : Cells → Cells) : Memory :=
  {m with arenas := if m.arenas.contains id then m.arenas.modify id f else m.arenas.insert id (f m.arenas[id]!)}

open _root_.Std _root_.Std.DHashMap.Internal in
private theorem bucketEdit (s : AssocList Nat (fun _ => Cells)) (k : Nat) (f : Cells → Cells) :
    AssocList.Const.modify k f s = s.replace k (f (s.get! k)) := by
  induction s with
  | nil => rfl
  | cons i x xs ih =>
    cases e : (i == k) <;> simp [AssocList.Const.modify,AssocList.replace,AssocList.get!,e,ih]

open _root_.Std _root_.Std.DHashMap.Internal in
private theorem writeArena_eq (m : Memory) (k : Nat) (f : Cells → Cells) :
    writeArena m k f = {m with arenas := m.arenas.insert k (f (m.arenas.get! k))} := by
  unfold writeArena
  split
  · rename_i h
    simp only [HashMap.contains,DHashMap.contains,Raw₀.contains] at h
    simp only [HashMap.modify,DHashMap.Const.modify,Raw₀.Const.modify,HashMap.insert,
      DHashMap.insert,Raw₀.insert,HashMap.get!,DHashMap.Const.get!,Raw₀.Const.get!,h,if_true,bucketEdit]
  · rfl

private def runArena (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (op : DestinationOp Nat Arg) : Result Effect := do
  match op with
  | .claim dst view index =>
    let id ← arena slots view
    let i ← readArg slots index
    let some .vacant := mem.arenas[id]![i.toNat]? | return ⟨false,slots,mem⟩
    return ⟨true,slots.set! dst (.some (.word i)),writeArena mem id (·.setIfInBounds i.toNat .reserved)⟩
  | .fill view ticket item =>
    let id ← arena slots view
    let i ← readArg slots (.reg ticket)
    let v ← liveAt slots item
    return ⟨true,(slots.set! ticket none).set! item none,writeArena mem id (Destination.settle · i.toNat v)⟩
  | .cancel view ticket =>
    let id ← arena slots view
    let i ← readArg slots (.reg ticket)
    return ⟨true,slots.set! ticket none,writeArena mem id (Destination.settle · i.toNat none)⟩
  | _ => destinationOp policy slots mem op

@[csimp] private theorem destinationOp_eq_runArena : destinationOp = runArena := by
  funext policy slots mem op
  cases op <;> simp only [runArena,writeArena_eq] <;> try rfl
  case claim dst view index =>
    simp only [destinationOp,Destination.claim?]
    congr 1
    funext id
    congr 1
    funext i
    cases mem.arenas[id]![i.toNat]? with
    | none => rfl
    | some x => cases x <;> rfl

/-- The edit may retain the original frame or publish a replacement for this slot. -/
@[simp] private abbrev editSlot (slots : Slots) (i : Nat) (edit : (Unit → Slots) → (Value → Slots) → α) :=
  edit (fun _ => slots) (fun v => slots.set! i (some v))

/-- Releasing a slot before running the edit permits reuse of its owned array. -/
@[inline] private def editInPlace (slots : Slots) (i : Nat) (edit : (Unit → Slots) → (Value → Slots) → α) :=
  let old := slots[i]!
  let frame := slots.set! i none
  edit (fun _ => frame.set! i old) (fun v => frame.set! i (some v))

@[csimp] private theorem editSlot_eq_inPlace : @editSlot = @editInPlace := by
  funext α slots i edit
  simp only [editSlot,editInPlace,Array.set!_eq_setIfInBounds,Array.setIfInBounds_setIfInBounds]
  by_cases fit : i < slots.size <;> simp [Array.setIfInBounds,getElem!_pos,fit]

@[inline, simp] private abbrev replaceSlot (slots : Slots) (i : Nat) (build : Unit → Value) :=
  editSlot slots i fun _ put => put (build ())

def runOp (policy : RunPolicy) (slots : Slots) (mem : Memory) (op : Op) : Result Effect :=
  let unchanged := fun ok => Effect.mk ok slots mem
  let publish := fun dst v => Effect.mk true (slots.set! dst (some v)) mem
  let publishWord := fun dst n => publish dst (.word n)
  let editBuffer (buf cap : Nat) (edit : Unit → Option (Array Value)) : Result Effect :=
    editSlot slots buf fun keep put => do
      let some updated := edit () | return ⟨false,keep (),mem⟩
      return ⟨true,put (.buffer cap updated),mem⟩
  let rearrange (table : Nat) (a b c : Arg)
      (change : Array (Option Value) → Nat → Nat → Nat → Option (Array (Option Value))) : Result Effect := do
    let (count, cells) ← readIndexed slots table
    let i ← readArg slots a; let j ← readArg slots b; let k ← readArg slots c
    editSlot slots table fun keep put => do
      let some xs := change cells i.toNat j.toNat k.toNat | return ⟨false,keep (),mem⟩
      return ⟨true,put (.indexed count xs),mem⟩
  match op with
  | .lend view root count elem => do
    let (v,updated) ← lendElements slots mem root count elem
    return ⟨true,slots.set! view (some (.byteView v)),updated⟩
  | .restore root view count elem edit => do
    let (v,updated) ← returnElements slots mem view root count elem edit
    return ⟨true,slots.set! root (some v),updated⟩
  | .endLoans loans => return ⟨true, loans.foldl (fun state i => state.set! i none) slots, mem⟩
  | .clear i => return ⟨true, slots.set! i none, mem⟩
  | .destination op => destinationOp policy slots mem op
  | .object op => objectOp slots mem op
  | .host h => hostOp slots mem h
  | .boolEq a b => do
    let x ← readArg slots (.reg a)
    let y ← readArg slots (.reg b)
    return unchanged (x == y)
  | .scalar dst op => do
    match ← scalarResult slots op with
    | some v => return publish dst v
    | none => return unchanged false
  | .set dst a => do return publishWord dst (← readArg slots a)
  | .countZeros side dst a => do
    return publishWord dst (side.count (← readArg slots a))
  | .bin fn dst a b => do
    let v := fn.eval (← readArg slots a) (← readArg slots b)
    return publishWord dst v
  | .divmod q r a b => do
    let n ← readArg slots a
    let d ← readArg slots b
    if d == 0 then return unchanged false
    return ⟨true, (slots.set! q (.some (.word (n / d)))).set! r (.some (.word (n % d))), mem⟩
  | .bank _ | .protocol _ | .choice => throw "protocol operation requires an executable schedule"
  | .joinStart => return unchanged policy.admitParallel
  | .cmp fn a b => do return unchanged (fn.eval (← readArg slots a) (← readArg slots b))
  | .lookup index table => do
    let i := (← readArg slots (.reg index)).toNat
    let some value := table.words[i]? | return unchanged false
    return ⟨true, slots.set! index (.some (.word value)), mem⟩
  | .select fn dst a b yes no => do
    let arg := if fn.eval (← readArg slots a) (← readArg slots b) then yes else no
    return publishWord dst (← readArg slots arg)
  | .move src dst => do
    let v ← liveAt slots src
    return ⟨true, (slots.set! src none).set! dst v, mem⟩
  | .drop i => do
    let v ← liveAt slots i
    return ⟨true, slots.set! i none, release v mem⟩
  | .inject dst tag fields => do
    let payload ← fields.mapM (liveAt slots)
    let moved := fields.foldl (fun s i => s.set! i none) slots
    return ⟨true, moved.set! dst (some (.record (.word tag.toUInt64 :: payload))), mem⟩
  | .caseOf src tag fields borrowed => do
    let (active,payload) ← variantAt slots src borrowed
    if active != tag then return unchanged false
    let frame := if borrowed then slots else slots.set! src none
    let opened := (fields.zip payload).foldl (fun (s : Slots) (i,v) => s.set! i (some (if borrowed then .reference v else v))) frame
    return ⟨true,opened,mem⟩
  | .openWindow ⟨dst,src,atByte,count,series⟩ => do
    let view ← readByteView slots src
    let n ← readArg slots count
    let start ← readWindowStart slots atByte view.length.toUInt64 n series
    let some child := start.bind (fun off => view.window off.toNat n.toNat) | return unchanged false
    return publish dst (.byteView child)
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
    if i ≥ cells.size then return unchanged false
    return ⟨true, replaceSlot slots owner (fun _ => .owner id (cells.set! i v)), mem⟩
  | .load dst source index => do
    let cells ← readWords slots source
    let i := (← readArg slots index).toNat
    let some v := cells[i]? | return unchanged false
    return publishWord dst v
  | .byteLoad dst source index layout => do
    let view ← readByteView slots source
    let i := (← readArg slots index).toNat
    if i + layout.bytes > view.length then return unchanged false
    return publishWord dst (view.wordAt mem i layout)
  | .octetLoad dst source index layout => do
    let .slice cells first stop ← liveAt slots source | throw "reference: expected an octet slice"
    let i := (← readArg slots index).toNat
    if i + layout.bytes > stop - first then return unchanged false
    let mut word : UInt64 := 0
    for lane in [:layout.bytes] do
      let some (.octet octet) := cells[first + i + lane]? | throw "reference: expected an initialized octet"
      word := word ||| (octet.toUInt64 <<< (layout.shiftAt lane).toUInt64)
    return publishWord dst word
  | .octetFind dst source j reverse => do
    let .slice cells first stop ← liveAt slots source | throw "reference: expected an octet slice"
    let .octet needle ← liveAt slots j | throw "reference: expected u8"
    let some i := octetSearchIndex cells first stop needle reverse | return unchanged false
    return publishWord dst i.toUInt64
  | .byteStore target index value layout => do
    let view ← readByteView slots target
    let i := (← readArg slots index).toNat
    let v ← readArg slots value
    let ok := decide (i + layout.bytes ≤ view.length ∧ v ≤ layout.maxValue ∧ view.external)
    return ⟨ok, slots, if ok then RepeatedStores.writeField view mem i v layout else mem⟩
  | .openSpan dst source start count => do
    let cells ← readWords slots source
    let start := (← readArg slots start).toNat
    let count := (← readArg slots count).toNat
    let some view := Span.project cells start count | return unchanged false
    return publish dst (.span view)
  | .openSlice dst source start count => do
    let cells ← match ← liveAt slots source with
      | .record fields | .reference (.record fields) => pure fields.toArray.toSubarray
      | .buffer _ values | .reference (.buffer _ values) => pure values.toSubarray
      | .compact _ cursor | .reference (.compact _ cursor) => pure cursor.pending.toArray.toSubarray
      | .slice values lo hi => pure (values.toSubarray lo hi)
      | _ => throw "reference: expected elements for a slice"
    let first := (← readArg slots start).toNat
    let size := (← readArg slots count).toNat
    let some view := Span.project cells first size | return unchanged false
    return publish dst (.slice view.array view.start view.stop)
  | .borrow dst source path => do
    return publish dst (.reference (← readPlace slots source path))
  | .compactOpen dst src start => do
    let (cap, cells) ← readBuffer slots src
    let position := (← readArg slots start).toNat
    if position > cells.size then return unchanged false
    return ⟨true, (slots.set! src none).set! dst (some (.compact cap (.startAt cells position))), mem⟩
  | .compactClose dst src => do
    let (cap, c) ← readCompact slots src
    let some cells := c.close | return unchanged false
    return ⟨true, (slots.set! src none).set! dst (some (.buffer cap cells)), mem⟩
  | .compactNext cursor dst => do
    let (cap, c) ← readCompact slots cursor
    let some (v, updated) := c.next | return unchanged false
    return ⟨true, (slots.set! cursor (some (.compact cap updated))).set! dst (some v), mem⟩
  | .compactNextBack cursor dst => do
    let (cap, c) ← readCompact slots cursor
    let some (v, updated) := c.nextBack | return unchanged false
    return ⟨true, (slots.set! cursor (some (.compact cap updated))).set! dst (some v), mem⟩
  | .compactKeep cursor src => do
    let (cap, c) ← readCompact slots cursor
    let item ← liveAt slots src
    editSlot slots cursor fun keep put => do
      let some updated := c.keep item | return ⟨false,keep (),mem⟩
      return ⟨true,(put (.compact cap updated)).set! src none,mem⟩
  | .compactLast dst cursor => do
    let (_, c) ← readCompact slots cursor
    let some last := c.kept.back? | return unchanged false
    return publish dst (.reference last)
  | .equalViews dst a b => do
    let same ← equalViewValues slots mem a b
    return publishWord dst (if same then 1 else 0)
  | .borrowCell dst store index => do
    let i := (← readArg slots index).toNat
    let value ← match ← liveAt slots store with
      | .record fields | .reference (.record fields) => pure fields[i]?
      | .buffer _ cells | .reference (.buffer _ cells) => pure cells[i]?
      | .slice cells lo hi => pure (cells.toSubarray lo hi)[i]?
      | .indexed _ cells | .reference (.indexed _ cells) => pure (cells[i]?.join)
      | _ => throw "reference: expected element storage"
    let some v := value | return unchanged false
    return publish dst (.reference v)
  | .cellStorage dst src narrow => do
    let (cap, cells) ← readBuffer slots src
    if narrow && (cap != 1 || cells.size != 1) then return unchanged false
    return ⟨true, (slots.set! src none).set! dst (some (.buffer cap cells)), mem⟩
  | .cellNew dst item => do
    let (allowed, mem) := Reference.request policy mem 1
    if !allowed then return ⟨false, slots, mem⟩
    let v ← liveAt slots item
    return ⟨true, (slots.set! item none).set! dst (.some (.buffer 1 #[v])), mem⟩
  | .cellTake src item => do
    let (_, cells) ← readBuffer slots src
    return ⟨true, (slots.set! src none).set! item cells[0]!, {mem with held := mem.held - 1}⟩
  | .init dst capacity => do
    let n := (← readArg slots capacity).toNat
    let (allowed, mem) := Reference.request policy mem n
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.buffer n #[])), mem⟩
  | .reserve buf capacity => do
    let store ← liveAt slots buf
    let some (old, grow) := store.growth | throw "reference: expected storage"
    let n := (← readArg slots capacity).toNat
    if n ≤ old then return unchanged true
    let (allowed, mem) := Reference.request policy mem (n - old)
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, replaceSlot slots buf (fun _ => grow n), mem⟩
  | .shrinkTo buf floor => do
    let (old, live) ← readBuffer slots buf
    let target := max live.size (← readArg slots floor).toNat
    if old ≤ target then return unchanged true
    -- A relocating allocator may need the new prefix before releasing the old block.
    let (allowed, mem) := Reference.request policy mem target
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (.buffer target live)), { mem with held := mem.held - old }⟩
  | .len dst buf => do
    let size ← readLength slots buf
    return publishWord dst size.toUInt64
  | .capacity dst buf => do
    let (cap, _) ← readBuffer slots buf
    return publishWord dst cap.toUInt64
  | .put buf elem => do
    let (cap, live) ← readBuffer slots buf
    if live.size ≥ cap then return unchanged false
    let v ← liveAt slots elem
    return ⟨true, replaceSlot (slots.set! elem none) buf (fun _ => .buffer cap (live.push v)), mem⟩
  | .take buf elem => do
    let (cap, live) ← readBuffer slots buf
    let some v := live.back? | return unchanged false
    return ⟨true, (replaceSlot slots buf (fun _ => .buffer cap live.pop)).set! elem v, mem⟩
  | .exchange buf index elem => do
    if let .record fields ← liveAt slots buf then
      let i := (← readArg slots index).toNat
      let some old := fields[i]? | return unchanged false
      let val ← liveAt slots elem
      let frame := replaceSlot slots buf (fun _ => .record (fields.set i val))
      return ⟨true,frame.set! elem old,mem⟩
    let (cap, live) ← readBuffer slots buf
    let i := (← readArg slots index).toNat
    let val ← liveAt slots elem
    editSlot slots buf fun keep put => do
      let some (updated,old) := IndexedBuffer.exchange live i val | return ⟨false,keep (),mem⟩
      return ⟨true,(put (.buffer cap updated)).set! elem old,mem⟩
  | .swap buf left right => do
    let (cap, live) ← readBuffer slots buf
    let i := (← readArg slots left).toNat; let j := (← readArg slots right).toNat
    editBuffer buf cap fun _ => IndexedBuffer.swap live i j
  | .reverseRange buf first count => do
    let (cap, live) ← readBuffer slots buf
    let i ← readArg slots first
    let n ← readArg slots count
    editBuffer buf cap fun _ => IndexedBuffer.reverseRange live i.toNat n.toNat
  | .copyWithin buf first stop dest => do
    let (cap, live) ← readBuffer slots buf
    let start ← readArg slots first
    let endAt ← readArg slots stop
    let dst ← readArg slots dest
    editBuffer buf cap fun _ => IndexedBuffer.copyWithin live start.toNat endAt.toNat dst.toNat
  | .extendWithin buf first stop => do
    let (cap, live) ← readBuffer slots buf
    let start ← readArg slots first
    let endAt ← readArg slots stop
    editBuffer buf cap fun _ => IndexedBuffer.extendWithin live cap start.toNat endAt.toNat
  | .copyFromSlice buf first stop src => do
    let (cap, live) ← readBuffer slots buf
    let start ← readArg slots first
    let endAt ← readArg slots stop
    let source ← readSlice slots src
    editBuffer buf cap fun _ => IndexedBuffer.copyFromSlice live start.toNat endAt.toNat source
  | .appendSlice buf src => do
    let (cap, live) ← readBuffer slots buf
    let source ← readSlice slots src
    editBuffer buf cap fun _ => IndexedBuffer.appendSlice live cap source
  | .releaseEmpty src => do
    let (count, capacity) ← match ← liveAt slots src with
      | .buffer cap live => pure (live.size, cap)
      | .indexed count cells => pure (count, cells.size)
      | _ => throw "reference: expected element storage"
    if count != 0 then return unchanged false
    return ⟨true, slots.set! src none, { mem with held := mem.held - capacity }⟩
  | .sinit dst capacity => do
    let cap := (← readArg slots capacity).toNat
    let (allowed, mem) := Reference.request policy mem cap
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.indexed 0 (Array.replicate cap none))), mem⟩
  | .sfind dst arr start limit => do
    let (_, cells) ← readIndexed slots arr
    let i := IndexedBuffer.findOccupied cells (← readArg slots start).toNat (← readArg slots limit).toNat
    return publishWord dst i.toUInt64
  | .smask dst arr start => do
    let (_, cells) ← readIndexed slots arr
    let bits := IndexedBuffer.occupiedMask cells (← readArg slots start).toNat
    return publishWord dst bits
  | .scap dst arr => do
    let (_, cells) ← readIndexed slots arr
    return publishWord dst cells.size.toUInt64
  | .slen dst arr => do
    let (n, _) ← readIndexed slots arr
    return publishWord dst n.toUInt64
  | .shas arr index => do
    let (_, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    return unchanged cells[i]?.join.isSome
  | .sput arr index elem => do
    let (n, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    let some none := cells[i]? | return unchanged false
    let v ← liveAt slots elem
    let stored := replaceSlot (slots.set! elem none) arr (fun _ => .indexed (n+1) (cells.set! i v))
    return ⟨true, stored, mem⟩
  | .exchangeField arr index field elem => do
    let (n, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    let some (.record fields) := cells[i]?.join | return unchanged false
    let old := fields[field]!
    let pair := Value.record (fields.set field (← liveAt slots elem))
    let frame := replaceSlot slots arr (fun _ => .indexed n (cells.set! i pair))
    return ⟨true, frame.set! elem old, mem⟩
  | .stake arr index elem => do
    let (n, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    let some v := cells[i]?.join | return unchanged false
    let taken := replaceSlot slots arr (fun _ => .indexed (n-1) (cells.set! i none))
    return ⟨true, taken.set! elem v, mem⟩
  | .srotate table first cut stop => rearrange table first cut stop IndexedBuffer.rotateOccupied
  | .smoveWithin table first stop dest => rearrange table first stop dest IndexedBuffer.moveWithin
  | .smove source fromIndex target toIndex => do
    let (srcCount, src) ← readIndexed slots source
    let (dstCount, dst) ← readIndexed slots target
    let i := (← readArg slots fromIndex).toNat
    let j := (← readArg slots toIndex).toNat
    let some v := src[i]?.join | return unchanged false
    let some none := dst[j]? | return unchanged false
    if source == target then
      let moved := replaceSlot slots source (fun _ => .indexed srcCount ((src.set! i none).set! j v))
      return ⟨true, moved, mem⟩
    let taken := replaceSlot slots source (fun _ => .indexed (srcCount-1) (src.set! i none))
    let moved := replaceSlot taken target (fun _ => .indexed (dstCount+1) (dst.set! j v))
    return ⟨true, moved, mem⟩
  | .hash .. | .hashRef .. | .equal .. | .compareKeys .. | .relateRefs .. => throw "reference: key derivation was not lowered"
  | .openScalar .. => throw "reference: numeric parameter was not specialized"
  | .call .. => throw "reference: call requires a continuation"

end Vive.Core.Reference
