import Vive.Core.IR.Operation
import Vive.Core.Destination
import Vive.IEEE
import Vive.Core.ByteLayout
import Vive.Core.RowWindows
import Vive.Core.Span.Project
import Vive.Core.Compaction.Cursor
import Vive.Core.IndexedBuffer.Operations

/-! Primitive reference instructions on slots and memory, with their frame-size proofs. -/
namespace Vive.Core

/-- Reference allocator policy. maxElements bounds all live owner words plus
    buffer and indexed capacity. Attempt zero is the first nonempty allocation or growth.
    A denied operation takes its normal failure edge. -/
structure RunPolicy where
  maxElements : Nat := 1048576
  denyAttempt : Option Nat := none
  /-- The serial reference schedule can exercise the original, untouched dispatch failure. -/
  admitParallel : Bool := true

namespace Reference

inductive ByteRegion
  | stored (id : Nat)
  | immutable (payload : Array UInt8)
  deriving Inhabited, DecidableEq, BEq

instance : Coe Nat ByteRegion where coe := .stored
instance (n : Nat) : OfNat ByteRegion n where ofNat := .stored n

def ByteRegion.valid (regions : Array ByteArray) : ByteRegion → Prop
  | .stored id => id < regions.size
  | .immutable _ => True

instance (regions : Array ByteArray) (r : ByteRegion) : Decidable (ByteRegion.valid regions r) := by
  cases r <;> unfold ByteRegion.valid <;> infer_instance

def ByteRegion.payload (regions : Array ByteArray) (r : ByteRegion) (h : ByteRegion.valid regions r) : ByteArray :=
  match r with
  | .stored id => regions[id]'h
  | .immutable data => ⟨data⟩

instance : GetElem (Array ByteArray) ByteRegion ByteArray ByteRegion.valid where
  getElem := ByteRegion.payload

def ByteRegion.stored? : ByteRegion → Option Nat
  | .stored id => some id
  | .immutable _ => none

def ByteRegion.set (r : ByteRegion) (regions : Array ByteArray) (data : ByteArray) : Array ByteArray :=
  match r with
  | .stored id => regions.set! id data
  | .immutable _ => regions

instance : GetElem? (Array ByteArray) ByteRegion ByteArray ByteRegion.valid where
  getElem? regions
    | .stored id => regions[id]?
    | .immutable data => some ⟨data⟩
  getElem! regions
    | .stored id => regions[id]!
    | .immutable data => ⟨data⟩

/-- Windows identify mutable storage or retain the bytes of a shared input. -/
structure ByteView where
  region : ByteRegion
  start : Nat
  length : Nat
  deriving Inhabited

/-- External storage may be edited only with the corresponding permission. -/
def ByteView.external (view : ByteView) := view.region.stored?.isSome

/-- Both call operands and local windows borrow the same half-open byte range.
    An empty range retains the parent address, even at its end. -/
def ByteView.window (parent : ByteView) (start count : Nat) : Option ByteView :=
  if start + count > parent.length then none else
    some {parent with start := if count == 0 then parent.start else parent.start + start, length := count}

inductive Value where
  | word (n : UInt64)
  | octet (n : UInt8)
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

def equalInteger : Value → Value → Bool
  | .word x, .word y => x == y
  | .octet x, .octet y => x == y
  | _, _ => false

def readCompact (slots : Slots) (i : Nat) : Result (Nat × Compaction Value) := do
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

def Value.growth : Value → Option (Nat × (Nat → Value))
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
  vacantRegions : Std.HashSet Nat := {}
  nextArena : Nat := 0
  arenas : Std.HashMap Nat (Array (Destination.Cell Value)) := {}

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


protected def request (policy : RunPolicy) (mem : Memory) (n : Nat) : Bool × Memory :=
  if n == 0 then (true, mem)
  else
    let allowed := mem.held + n ≤ policy.maxElements && policy.denyAttempt != some mem.attempts
    (allowed, { mem with attempts := mem.attempts + 1, held := if allowed then mem.held + n else mem.held })

open Compaction in
private theorem unreadMemberSize {α} [SizeOf α] {x : α} (u : Unread α) (h : x ∈ u.toList) :
    sizeOf x < sizeOf u := by
  rw [← Unread.ofList_toList u] at *
  generalize u.toList = xs at *
  simp only [Unread.toList_ofList] at h
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    have step : sizeOf y < sizeOf (Unread.ofList (y :: ys)) ∧
        sizeOf (Unread.ofList ys) < sizeOf (Unread.ofList (y :: ys)) := by
      change _ < sizeOf (Unread.cons y (Unread.ofList ys)) ∧
        _ < sizeOf (Unread.cons y (Unread.ofList ys))
      cases Unread.ofList ys with
      | mk pred spine n witness => simp +arith [Unread.cons]
    rcases List.mem_cons.mp h with rfl | ht
    · exact step.1
    · exact Nat.lt_trans (ih ht) step.2

private theorem compactMemberSize (cap : Nat) (c : Compaction Value) (h : x ∈ c.contents) :
    sizeOf x < sizeOf (Value.compact cap c) := by
  rcases c with ⟨kept,holes,pending⟩
  simp only [Compaction.contents, Compaction.unread, List.mem_append] at h
  rcases h with h | h
  · have b := Array.sizeOf_lt_of_mem (as := kept) (a := x) (by simpa using h)
    simp +arith at *
    omega
  · have b := unreadMemberSize pending h
    simp +arith at *
    omega

/-- Release stored fields in reverse declaration or index order. Views borrow their contents. -/
def release (v : Value) (mem : Memory) : Memory :=
  match v with
  | .word _ | .octet _ | .fp .. | .span _ | .byteView _ | .reference _ | .slice .. => mem
  | .opaque identity token => { mem with hostReleased := mem.hostReleased.push (identity, token) }
  | .owner id cells => { mem with held := mem.held - cells.size, released := mem.released.push id }
  | .record fields => fields.foldr (fun v m => release v m) mem
  | .buffer cap elems => elems.foldr (fun v m => release v m) { mem with held := mem.held - cap }
  | .compact cap c => (wfParam c.contents).foldr (fun v m => release v m) { mem with held := mem.held - cap }
  | .indexed _ cells =>
    cells.foldr (fun cell m => match _selected : cell with
      | none => m
      | some v => release v m) { mem with held := mem.held - cells.size }
termination_by sizeOf v
decreasing_by
  · have h := List.sizeOf_lt_of_mem (as := fields) (a := v) (by assumption)
    simp +arith
    omega
  · have h := Array.sizeOf_lt_of_mem (as := elems) (a := v) (by assumption)
    simp +arith
    omega
  · exact compactMemberSize _ _ (by assumption)
  · have h := Array.sizeOf_lt_of_mem (as := cells) (a := some v)
      (by simpa [← _selected] using ‹cell ∈ cells›)
    simp +arith at h ⊢
    omega

structure Effect where
  ok : Bool
  slots : Slots
  mem : Memory

def newOwner (policy : RunPolicy) (slots : Slots) (mem : Memory) (dst size : Nat)
    (initial : Unit → Result (Array UInt64)) : Result Effect := do
  let (allowed, mem) := Reference.request policy mem size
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

def equalViewValues (slots : Slots) (mem : Memory) (a b : Nat) : Result Bool := do
  match ← liveAt slots a with
  | .byteView x =>
    let y ← readByteView slots b
    if x.length != y.length then return false
    let xs := mem.regions[x.region]!
    let ys := mem.regions[y.region]!
    for i in [:x.length] do
      if xs[x.start+i]! != ys[y.start+i]! then return false
    return true
  | _ =>
    let x := IndexedBuffer.materialize (← readSlice slots a)
    let y := IndexedBuffer.materialize (← readSlice slots b)
    return x.isEqv y equalInteger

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
  | .ofWord p a => do return some (.fp p (IEEE.ofWord p (← readArg slots a)))
  | .convert p q i => do return some (.fp q (IEEE.convert p q (← readFloat slots p i)))
  | .neg p i => do return some (.fp p (IEEE.negate p (← readFloat slots p i)))
  | .sqrt p i => do return some (.fp p (IEEE.sqrt p (← readFloat slots p i)))
  | .binary p op i j => do return some (.fp p (op.apply p (← readFloat slots p i) (← readFloat slots p j)))
  | .fma p i j k => do
    return some (.fp p (IEEE.fma p (← readFloat slots p i) (← readFloat slots p j) (← readFloat slots p k)))

private def matchesOctet (cells : Array Value) (atByte : Nat) (needle : UInt8) : Bool :=
  match cells[atByte]? with
  | some (.octet b) => b == needle
  | _ => false

def octetSearchIndex (cells : Array Value) (first stop : Nat) (needle : UInt8) (reverse : Bool) :
    Option Nat :=
  let forward := List.range (stop - first)
  (if reverse then forward.reverse else forward).find? (fun i => matchesOctet cells (first+i) needle)

/-- Every result is inside the borrowed interval and selects the requested value. -/
theorem octetSearch_hit (hit : octetSearchIndex cells first stop needle reverse = some i) :
    i < stop - first ∧ cells[first+i]? = some (.octet needle) := by
  unfold octetSearchIndex at hit
  have member := List.mem_of_find?_eq_some hit
  have matched := List.find?_some hit
  constructor
  · cases reverse <;> simpa using member
  · simp only [matchesOctet] at matched
    split at matched <;> simp_all

def pushOctet (xs : ByteArray) (cell : Value) : Result ByteArray := do
  let .octet x := cell | throw "reference: expected octet"
  return xs.push x

/-- A shared projection needs no region in the mutable store. -/
def sharedOctets (value : Value) : Result ByteView := do
  let cells ← match value with
    | .slice xs first stop => pure (xs.toSubarray first stop)
    | .record fields | .reference (.record fields) => pure fields.toArray.toSubarray
    | .buffer _ xs | .reference (.buffer _ xs) => pure xs.toSubarray
    | _ => throw "reference: expected shared octet storage"
  let data ← cells.foldlM pushOctet (ByteArray.emptyWithCapacity cells.size)
  return ⟨.immutable data.data,0,data.size⟩

def hostResult (slots : Slots) (mem : Memory) (op : HostView.Op) : Result (Bool × Option Value) := do
  let text := fun i => do
    let view ← readByteView slots i
    let some bytes := mem.regions[view.region]? | throw "reference: unknown host text region"
    return (bytes.extract view.start (view.start + view.length)).data
  match op with
  | .field _ src _ _ index =>
    let .reference (.record fields) ← liveAt slots src | throw "reference: expected a host record"
    let some value := fields[index]? | throw "reference: missing host field"
    return (true, some value)
  | .get _ src index =>
    let .slice cells first stop ← liveAt slots src | throw "reference: expected a host slice"
    let i := (← readArg slots index).toNat
    if first + i ≥ stop then return (false, none)
    return (true, some cells[first+i]!)
  | .shareBytes _ src => return (true,some (.byteView (← sharedOctets (← liveAt slots src))))
  | .table _ _ rows =>
    let cells := (← rows.mapM (liveAt slots)).toArray
    return (true, some (.slice cells 0 cells.size))
  | .textEq a b => return ((← text a) == (← text b), none)

def hostOp (slots : Slots) (mem : Memory) (op : HostView.Op) : Result Effect := do
  let (ok,value) ← hostResult slots mem op
  let frame := match op.destination, value with
    | some dst, some v => slots.set! dst (some v)
    | _, _ => slots
  return ⟨ok,frame,mem⟩

/-- Model values store octets in a typed vector. While borrowed, the byte
    region is authoritative. Native views point into that vector directly. -/
def lendOctets (slots : Slots) (mem : Memory) (root : Nat) : Result (ByteView × Memory) := do
  let cells ← match ← liveAt slots root with
    | .buffer _ xs | .reference (.buffer _ xs) => pure xs.toSubarray
    | .slice xs first stop => pure (xs.toSubarray first stop)
    | _ => throw "reference: expected dense octets"
  let data ← cells.foldlM pushOctet (ByteArray.emptyWithCapacity cells.size)
  return (⟨mem.regions.size, 0, data.size⟩,{mem with regions := mem.regions.push data})

def returnOctets (slots : Slots) (mem : Memory) (loan root : Nat) (edit : Bool) :
    Result (Value × Memory) := do
  let view ← readByteView slots loan
  let value ← liveAt slots root
  let restored ← if !edit then pure value else do
    let .buffer cap _ := value | throw "reference: expected an exclusive buffer"
    pure (.buffer cap (mem.regions[view.region]!.data.map Value.octet))
  let some region := view.region.stored? | return (value,mem)
  let mut regions := mem.regions
  let mut vacant := mem.vacantRegions
  if region + 1 == regions.size then
    regions := regions.pop
    for _ in [:vacant.size] do
      if !vacant.contains (regions.size-1) then break
      vacant := vacant.erase (regions.size-1)
      regions := regions.pop
  else
    regions := regions.set! region ByteArray.empty
    vacant := vacant.insert region
  return (restored,{mem with regions, vacantRegions := vacant})
/-- Raw object windows share the byte region. Readers decode a fresh value
    and check every restricted field before publishing it. -/
def readObject (shape : ObjectShape) (data : ByteArray) (atByte : Nat) : Option Value := do
  match shape with
  | .scalar ty =>
    let mut bits : UInt64 := 0
    for i in [:shape.layout.size] do
      bits := bits ||| (data[atByte+i]!.toUInt64 <<< (8*i).toUInt64)
    match ty with
    | .fp p => return .fp p (BitVec.ofNat p.width bits.toNat)
    | .boolean => guard (bits ≤ 1); return .word bits
    | _ =>
      let d ← ty.intDomain?
      let value := d.rep.decode bits
      guard (d.contains value)
      return integerValue d (intWord value)
  | .array n e =>
    let stride := e.layout.size
    return .record (← (List.range n).mapM fun i => readObject e data (atByte+i*stride))
  | .product _ fields =>
    return .record (← (fields.attach.zip shape.layout.offsets).mapM fun (f,off) => readObject f.val data (atByte+off))
termination_by sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

/-- Store only initialized members. Bytes in native padding remain untouched. -/
def writeObject (shape : ObjectShape) (data : ByteArray) (atByte : Nat)
    (value : Value) : ByteArray := Id.run do
  match shape, value with
  | .array _ e, .record items =>
    let stride := e.layout.size
    return items.zipIdx.foldl (fun bs (v,i) => writeObject e bs (atByte+i*stride) v) data
  | .product _ fields, .record items =>
    return ((fields.attach.zip shape.layout.offsets).zip items).foldl
      (fun bs ((f,off),v) => writeObject f.val bs (atByte+off) v) data
  | _, v =>
    let bits := match v with
      | .word w => w | .octet x => x.toUInt64 | .fp _ x => x.toNat.toUInt64 | _ => unreachable!
    let mut bytes := data
    for i in [:shape.layout.size] do
      bytes := bytes.set! (atByte+i) (bits >>> (8*i).toUInt64).toUInt8
    return bytes
termination_by sizeOf shape
decreasing_by
  · simp; omega
  · have := List.sizeOf_lt_of_mem f.property
    simp; omega

def Value.referent : Value → Value
  | .reference v => v
  | v => v

/-- The payload of a shared slice excludes the rest of its backing array. -/
def ElementLoan.payload : LoanExtent → Value → Result (Nat × Value)
  | .place _, value => pure (1,.record [value.referent])
  | .fixed n _, value => pure (n,value.referent)
  | .slice, .slice xs first stop =>
    let cells := xs.extract first stop
    pure (cells.size,.record cells.toList)
  | .slice, _ => throw "reference: expected a slice"
  | .buffer _, .buffer _ xs => pure (xs.size,.record xs.toList)
  | .buffer _, _ => throw "reference: expected a buffer"

/-- Native borrows initialized elements directly. Reference represents
    their bytes in a fresh region with a descriptor measured in elements. -/
def lendElements (slots : Slots) (mem : Memory) (root : Nat) (extent : LoanExtent) (elem : Ty) : Result (ByteView × Memory) := do
  let value ← liveAt slots root
  let (count,items) ← ElementLoan.payload extent value
  let shape := ObjectShape.array count (extent.element elem)
  let data := writeObject shape ⟨Array.replicate shape.layout.size 0⟩ 0 items
  return (⟨mem.regions.size, 0, count⟩, {mem with regions := mem.regions.push data})

/-- Restore only initialized elements, retaining the original buffer capacity. -/
def ElementLoan.restore (extent : LoanExtent) (elem : Ty) (data : ByteArray) (value : Value) : Option Value :=
  match extent with
  | .place shape => readObject shape data 0
  | .fixed n shape => readObject (.array n (shape.getD (.scalar elem))) data 0
  | .slice => none
  | .buffer shape => do
    let .buffer cap xs := value | none
    let .record ys ← readObject (.array xs.size shape) data 0 | none
    return .buffer cap ys.toArray

def returnElements (slots : Slots) (mem : Memory) (loan root : Nat) (extent : LoanExtent) (elem : Ty) (edit : Bool) :
    Result (Value × Memory) := do
  let (value,after) ← returnOctets slots mem loan root false
  if !edit then return (value,after)
  let view ← readByteView slots loan
  if !view.external then return (value,after)
  let some updated := ElementLoan.restore extent elem mem.regions[view.region]! value
    | throw "reference: invalid element loan restoration"
  return (updated,after)

def objectOp (slots : Slots) (mem : Memory) (op : ObjectOp Nat Arg) : Result Effect := do
  let refused : Effect := ⟨false,slots,mem⟩
  let publish := fun dst v => Effect.mk true (slots.set! dst (some v)) mem
  match op with
  | .lend view root count elem =>
    let (v,updated) ← lendElements slots mem root count elem
    return ⟨true,slots.set! view (some (.byteView v)),updated⟩
  | .restore root view count elem edit =>
    let (v,updated) ← returnElements slots mem view root count elem edit
    return ⟨true,slots.set! root (some v),updated⟩
  | .beginPrefix dst _ => return publish dst (.record [])
  | .openPrefix dst src _ =>
    let v ← liveAt slots src
    return ⟨true, (slots.set! src none).set! dst (some v),mem⟩
  | .closePrefix dst src count =>
    let .record xs ← liveAt slots src | throw "reference: expected an inline array prefix"
    if xs.length != count then return refused
    return ⟨true, (slots.set! src none).set! dst (some (.record xs)),mem⟩
  | .pushPrefix home item count =>
    let .record xs ← liveAt slots home | throw "reference: expected an inline array prefix"
    if xs.length >= count then return refused
    let v ← liveAt slots item
    return ⟨true, (slots.set! item none).set! home (some (.record (xs ++ [v]))),mem⟩
  | .popPrefix home item =>
    let .record xs ← liveAt slots home | throw "reference: expected an inline array prefix"
    let some v := xs.getLast? | return refused
    return ⟨true, (slots.set! home (some (.record xs.dropLast))).set! item (some v),mem⟩
  | .fill dst src count =>
    return publish dst (.record (List.replicate count (← liveAt slots src)))
  | .view dst src off count opening =>
    let parent ← readByteView slots src
    let start := (← readArg slots off).toNat
    let n := (← readArg slots count).toNat
    if opening.byElement then
      if start + n > parent.length ∨ (opening.mode = .toBytes ∧ n * opening.layout.size ≥ 2^64) then return refused
      let pos := if n == 0 then parent.start else parent.start + start * opening.layout.size
      let length := if opening.mode == .toBytes then n * opening.layout.size else n
      return publish dst (.byteView {parent with start := pos, length})
    else
      let some child := parent.window start (n * opening.layout.size) | return refused
      if n != 0 && child.start % opening.layout.alignment != 0 then return refused
      return publish dst (.byteView {child with length := n})
  | .project dst src idx projection =>
    let view ← readByteView slots src
    let i := (← readArg slots idx).toNat
    if i ≥ view.length then return refused
    let start := view.start + i * projection.parent.layout.size
    if (readObject projection.parent mem.regions[view.region]! start).isNone then return refused
    return publish dst (.byteView {view with start := start + projection.offset, length := projection.count})
  | .read dst src idx shape =>
    let view ← readByteView slots src
    let i := (← readArg slots idx).toNat
    if i ≥ view.length then return refused
    let some item := readObject shape mem.regions[view.region]! (view.start+i*shape.layout.size)
      | return refused
    return publish dst item
  | .write dst idx src shape =>
    let view ← readByteView slots dst
    let i := (← readArg slots idx).toNat
    if i ≥ view.length || !view.external then return refused
    let bytes := writeObject shape mem.regions[view.region]! (view.start+i*shape.layout.size) (← liveAt slots src)
    return ⟨true,slots,{mem with regions := view.region.set mem.regions bytes}⟩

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

def runOp (policy : RunPolicy) (slots : Slots) (mem : Memory) : Op → Result Effect
  | .lendOctets dst src => do
    let (view,updated) ← lendOctets slots mem src
    return ⟨true, slots.set! dst (some (.byteView view)), updated⟩
  | .returnOctets dst src edit => do
    let (value,updated) ← returnOctets slots mem dst src edit
    return ⟨true, slots.set! src (some value), updated⟩
  | .endLoans loans => return ⟨true, loans.foldl (fun state i => state.set! i none) slots, mem⟩
  | .clear i => return ⟨true, slots.set! i none, mem⟩
  | .destination op => destinationOp policy slots mem op
  | .object op => objectOp slots mem op
  | .host h => hostOp slots mem h
  | .boolEq a b => do
    let x ← readArg slots (.reg a)
    let y ← readArg slots (.reg b)
    return ⟨x == y,slots,mem⟩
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
  | .bank _ | .protocol _ | .choice => throw "protocol operation requires an executable schedule"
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
  | .inject dst tag fields => do
    let payload ← fields.mapM (liveAt slots)
    let moved := fields.foldl (fun s i => s.set! i none) slots
    return ⟨true, moved.set! dst (some (.record (.word tag.toUInt64 :: payload))), mem⟩
  | .caseOf src tag fields borrowed => do
    let (active,payload) ← variantAt slots src borrowed
    if active != tag then return ⟨false, slots, mem⟩
    let frame := if borrowed then slots else slots.set! src none
    let opened := (fields.zip payload).foldl (fun (s : Slots) (i,v) => s.set! i (some (if borrowed then .reference v else v))) frame
    return ⟨true,opened,mem⟩
  | .openWindow ⟨dst,src,atByte,count,series⟩ => do
    let view ← readByteView slots src
    let n ← readArg slots count
    let start ← readWindowStart slots atByte view.length.toUInt64 n series
    let some child := start.bind (fun off => view.window off.toNat n.toNat) | return ⟨false,slots,mem⟩
    return ⟨true,slots.set! dst (some (.byteView child)),mem⟩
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
  | .octetLoad dst source index layout => do
    let .slice cells first stop ← liveAt slots source | throw "reference: expected an octet slice"
    let i := (← readArg slots index).toNat
    if i + layout.bytes > stop - first then return ⟨false, slots, mem⟩
    let mut word : UInt64 := 0
    for lane in [:layout.bytes] do
      let some (.octet octet) := cells[first + i + lane]? | throw "reference: expected an initialized octet"
      word := word ||| (octet.toUInt64 <<< (layout.shiftAt lane).toUInt64)
    return ⟨true, slots.set! dst (.some (.word word)), mem⟩
  | .octetFind dst source j reverse => do
    let .slice cells first stop ← liveAt slots source | throw "reference: expected an octet slice"
    let .octet needle ← liveAt slots j | throw "reference: expected u8"
    let some i := octetSearchIndex cells first stop needle reverse | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.word i.toUInt64)), mem⟩
  | .byteStore target index value layout => do
    let view ← readByteView slots target
    let i := (← readArg slots index).toNat
    let v ← readArg slots value
    if (i + layout.bytes > view.length || v > layout.maxValue) || !view.external then return ⟨false, slots, mem⟩
    let start := view.start + i
    let mut data := mem.regions[view.region]!
    for lane in [:layout.bytes] do
      data := data.set! (start + lane) (v >>> (layout.shiftAt lane).toUInt64).toUInt8
    return ⟨true, slots, { mem with regions := view.region.set mem.regions data }⟩
  | .openSpan dst source start count => do
    let cells ← readWords slots source
    let start := (← readArg slots start).toNat
    let count := (← readArg slots count).toNat
    let some view := Span.project cells start count | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.span view)), mem⟩
  | .openSlice dst source start count => do
    let cells ← match ← liveAt slots source with
      | .record fields | .reference (.record fields) => pure fields.toArray.toSubarray
      | .buffer _ values | .reference (.buffer _ values) => pure values.toSubarray
      | .compact _ cursor | .reference (.compact _ cursor) => pure cursor.pending.toArray.toSubarray
      | .slice values lo hi => pure (values.toSubarray lo hi)
      | _ => throw "reference: expected elements for a slice"
    let first := (← readArg slots start).toNat
    let size := (← readArg slots count).toNat
    let some view := Span.project cells first size | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (some (.slice view.array view.start view.stop)), mem⟩
  | .borrow dst source path => do
    return ⟨true, slots.set! dst (.some (.reference (← readPlace slots source path))), mem⟩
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
  | .equalViews dst a b => do
    let same ← equalViewValues slots mem a b
    return ⟨true, slots.set! dst (some (.word (if same then 1 else 0))), mem⟩
  | .borrowCell dst store index => do
    let i := (← readArg slots index).toNat
    let value ← match ← liveAt slots store with
      | .record fields | .reference (.record fields) => pure fields[i]?
      | .buffer _ cells | .reference (.buffer _ cells) => pure cells[i]?
      | .slice cells lo hi => pure (cells.toSubarray lo hi)[i]?
      | .indexed _ cells | .reference (.indexed _ cells) => pure (cells[i]?.join)
      | _ => throw "reference: expected element storage"
    let some v := value | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! dst (.some (.reference v)), mem⟩
  | .cellStorage dst src narrow => do
    let (cap, cells) ← readBuffer slots src
    if narrow && (cap != 1 || cells.size != 1) then return ⟨false, slots, mem⟩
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
    if n ≤ old then return ⟨true, slots, mem⟩
    let (allowed, mem) := Reference.request policy mem (n - old)
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (grow n)), mem⟩
  | .shrinkTo buf floor => do
    let (old, live) ← readBuffer slots buf
    let target := max live.size (← readArg slots floor).toNat
    if old ≤ target then return ⟨true, slots, mem⟩
    -- A relocating allocator may need the new prefix before releasing the old block.
    let (allowed, mem) := Reference.request policy mem target
    if !allowed then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (.buffer target live)), { mem with held := mem.held - old }⟩
  | .len dst buf => do
    let size ← readLength slots buf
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
    if let .record fields ← liveAt slots buf then
      let i := (← readArg slots index).toNat
      let some old := fields[i]? | return ⟨false,slots,mem⟩
      let updated := fields.set i (← liveAt slots elem)
      return ⟨true, (slots.set! buf (.some (.record updated))).set! elem old, mem⟩
    let (cap, live) ← readBuffer slots buf
    let i := (← readArg slots index).toNat
    let some (updated, old) := IndexedBuffer.exchange live i (← liveAt slots elem) | return ⟨false, slots, mem⟩
    return ⟨true, (slots.set! buf (.some (.buffer cap updated))).set! elem old, mem⟩
  | .swap buf left right => do
    let (cap, live) ← readBuffer slots buf
    let i := (← readArg slots left).toNat; let j := (← readArg slots right).toNat
    let some updated := IndexedBuffer.swap live i j | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (.buffer cap updated)), mem⟩
  | .reverseRange buf first count => do
    let (cap, live) ← readBuffer slots buf
    let some updated := IndexedBuffer.reverseRange live (← readArg slots first).toNat
        (← readArg slots count).toNat | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (some (.buffer cap updated)), mem⟩
  | .copyWithin buf first stop dest => do
    let (cap, live) ← readBuffer slots buf
    let some updated := IndexedBuffer.copyWithin live (← readArg slots first).toNat
        (← readArg slots stop).toNat (← readArg slots dest).toNat | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (.buffer cap updated)), mem⟩
  | .extendWithin buf first stop => do
    let (cap, live) ← readBuffer slots buf
    let some updated := IndexedBuffer.extendWithin live cap (← readArg slots first).toNat
        (← readArg slots stop).toNat | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (.some (.buffer cap updated)), mem⟩
  | .copyFromSlice buf first stop src => do
    let (cap, live) ← readBuffer slots buf
    let start ← readArg slots first
    let endAt ← readArg slots stop
    let source ← readSlice slots src
    let some updated := IndexedBuffer.copyFromSlice live start.toNat endAt.toNat source
      | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (some (.buffer cap updated)), mem⟩
  | .appendSlice buf src => do
    let (cap, live) ← readBuffer slots buf
    let source ← readSlice slots src
    let some updated := IndexedBuffer.appendSlice live cap source | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! buf (some (.buffer cap updated)), mem⟩
  | .releaseEmpty src => do
    let (count, capacity) ← match ← liveAt slots src with
      | .buffer cap live => pure (live.size, cap)
      | .indexed count cells => pure (count, cells.size)
      | _ => throw "reference: expected element storage"
    if count != 0 then return ⟨false, slots, mem⟩
    return ⟨true, slots.set! src none, { mem with held := mem.held - capacity }⟩
  | .sinit dst capacity => do
    let cap := (← readArg slots capacity).toNat
    let (allowed, mem) := Reference.request policy mem cap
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
  | .exchangeField arr index field elem => do
    let (n, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    let some (.record fields) := cells[i]?.join | return ⟨false, slots, mem⟩
    let old := fields[field]!
    let pair := Value.record (fields.set field (← liveAt slots elem))
    let table := Value.indexed n (cells.set! i pair)
    return ⟨true, (slots.set! arr table).set! elem old, mem⟩
  | .stake arr index elem => do
    let (n, cells) ← readIndexed slots arr
    let i := (← readArg slots index).toNat
    let some v := cells[i]?.join | return ⟨false, slots, mem⟩
    let table := Value.indexed (n-1) (cells.set! i none)
    return ⟨true, (slots.set! arr table).set! elem v, mem⟩
  | .srotate table first cut stop => do
    let (count, cells) ← readIndexed slots table
    let first ← readArg slots first; let cut ← readArg slots cut; let stop ← readArg slots stop
    let some rotated := IndexedBuffer.rotateOccupied cells first.toNat cut.toNat stop.toNat
      | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! table (some (.indexed count rotated)), mem⟩
  | .smoveWithin table first stop dest => do
    let (count, cells) ← readIndexed slots table
    let first ← readArg slots first; let stop ← readArg slots stop; let dest ← readArg slots dest
    let some moved := IndexedBuffer.moveWithin cells first.toNat stop.toNat dest.toNat
      | return ⟨false, slots, mem⟩
    return ⟨true, slots.set! table (some (.indexed count moved)), mem⟩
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

/-- Taking the last live item transfers it unchanged, shortens the buffer
    by one and preserves memory accounting. The empty case takes the refusal
    edge even when the buffer has spare capacity. -/
theorem take_buffer (held : liveAt slots buf = .ok (.buffer cap cells)) :
    runOp policy slots mem (.take buf elem) =
      match cells.back? with
      | some v => .ok ⟨true, (slots.set! buf (some (.buffer cap cells.pop))).set! elem (some v), mem⟩
      | none => .ok ⟨false, slots, mem⟩ := by
  have read : readBuffer slots buf = .ok (cap, cells) := by
    simp [readBuffer, held, bind, Except.bind, pure, Except.pure]
  cases last : cells.back? <;>
    simp [runOp, read, last, bind, Except.bind, pure, Except.pure]

/-- The source is copied between the original prefix and suffix. Any invalid
    extent returns the original slots and neither outcome changes memory. -/
theorem copyFromSlice_at (root : liveAt slots buf = .ok (.buffer cap live))
    (view : liveAt slots src = .ok (.slice cells lo hi))
    (start : readArg slots first = .ok a) (stopAt : readArg slots stop = .ok b) :
    runOp policy slots mem (.copyFromSlice buf first stop src) =
      if a.toNat ≤ b.toNat ∧ b.toNat ≤ live.size ∧ b.toNat - a.toNat = (cells.toSubarray lo hi).size then
        .ok ⟨true, slots.set! buf (some (.buffer cap (live.extract 0 a.toNat ++
          (IndexedBuffer.materialize (cells.toSubarray lo hi)) ++ live.extract b.toNat live.size))), mem⟩
      else .ok ⟨false, slots, mem⟩ := by
  have dest : readBuffer slots buf = .ok (cap, live) := by
    simp [readBuffer, root, bind, Except.bind, pure, Except.pure]
  have source : readSlice slots src = .ok (cells.toSubarray lo hi) := by
    simp [readSlice, view, bind, Except.bind, pure, Except.pure]
  by_cases fits : a.toNat ≤ b.toNat ∧ b.toNat ≤ live.size ∧ b.toNat - a.toNat = (cells.toSubarray lo hi).size <;>
    simp [runOp, dest, start, stopAt, source, IndexedBuffer.copyFromSlice, fits, bind, Except.bind, pure, Except.pure]

/-- Reversal changes only the buffer slot. Refusal preserves the whole frame
    and both outcomes preserve allocator state. -/
theorem reverseRange_at (root : liveAt slots buf = .ok (.buffer cap live))
    (start : readArg slots first = .ok a) (length : readArg slots count = .ok n) :
    runOp policy slots mem (.reverseRange buf first count) =
      match IndexedBuffer.reverseRange live a.toNat n.toNat with
      | some updated => .ok ⟨true, slots.set! buf (some (.buffer cap updated)), mem⟩
      | none => .ok ⟨false, slots, mem⟩ := by
  have dest : readBuffer slots buf = .ok (cap, live) := by
    simp [readBuffer, root, bind, Except.bind, pure, Except.pure]
  cases found : IndexedBuffer.reverseRange live a.toNat n.toNat <;>
    simp [runOp, dest, start, length, found, bind, Except.bind, pure, Except.pure]

/-- A successful put appends the complete resident and consumes its slot.
    Capacity refusal preserves both slots and the allocator history. -/
theorem put_at (root : liveAt slots buf = .ok (.buffer cap live))
    (item : liveAt slots elem = .ok value) :
    runOp policy slots mem (.put buf elem) =
      if live.size < cap then
        .ok ⟨true, (slots.set! elem none).set! buf (some (.buffer cap (live.push value))), mem⟩
      else .ok ⟨false, slots, mem⟩ := by
  have dest : readBuffer slots buf = .ok (cap, live) := by
    simp [readBuffer, root, bind, Except.bind, pure, Except.pure]
  by_cases room : live.size < cap
  · simp [runOp, dest, item, room, Nat.not_le_of_lt room, bind, Except.bind, pure, Except.pure]
  · simp [runOp, dest, room, Nat.le_of_not_gt room, bind, Except.bind, pure, Except.pure]

/-- A borrowed run appends to one destination slot only. A capacity refusal preserves
    the complete incoming frame. Neither outcome takes an allocator step. -/
theorem appendSlice_at (root : liveAt slots buf = .ok (.buffer cap live))
    (view : liveAt slots src = .ok (.slice cells lo hi)) :
    runOp policy slots mem (.appendSlice buf src) =
      if live.size + (cells.toSubarray lo hi).size ≤ cap then
        .ok ⟨true, slots.set! buf (some (.buffer cap (live ++ (IndexedBuffer.materialize (cells.toSubarray lo hi))))), mem⟩
      else .ok ⟨false, slots, mem⟩ := by
  have dest : readBuffer slots buf = .ok (cap, live) := by
    simp [readBuffer, root, bind, Except.bind, pure, Except.pure]
  have source : readSlice slots src = .ok (cells.toSubarray lo hi) := by
    simp [readSlice, view, bind, Except.bind, pure, Except.pure]
  by_cases fits : live.size + (cells.toSubarray lo hi).size ≤ cap <;>
    simp [runOp, dest, source, IndexedBuffer.appendSlice, fits, bind, Except.bind, pure, Except.pure]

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

/-- A buffer swap exchanges two initialized positions and uses no allocator
    state. If either index is outside the backing, the original frame returns. -/
theorem swap_buffer_at (root : liveAt slots buf = .ok (.buffer cap cells))
    (leftAt : readArg slots left = .ok i) (rightAt : readArg slots right = .ok j) :
    runOp policy slots mem (.swap buf left right) =
      match IndexedBuffer.swap cells i.toNat j.toNat with
      | none => .ok ⟨false, slots, mem⟩
      | some updated => .ok ⟨true, slots.set! buf (some (.buffer cap updated)), mem⟩ := by
  simp only [runOp,readBuffer,root,leftAt,rightAt,bind,pure,Except.bind,Except.pure]
  cases IndexedBuffer.swap cells i.toNat j.toNat <;> rfl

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

/-- A refused octet field read keeps both the owner and destination state. -/
theorem octetLoad_refuses_past_slice (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (dst src first stop : Nat) (cells : Array Value) (offset : UInt64) (layout : ByteLayout)
    (live : liveAt slots src = .ok (.slice cells first stop))
    (past : offset.toNat + layout.bytes > stop - first) :
    runOp policy slots mem (.octetLoad dst src (.lit offset) layout) = .ok ⟨false, slots, mem⟩ := by
  simp [runOp, live, readArg, past, bind, Except.bind, pure, Except.pure]

/-- An absent octet leaves the destination, borrowed source and memory untouched. -/
theorem octetFind_absent (policy : RunPolicy) (slots : Slots) (mem : Memory)
    (dst src j first stop : Nat) (cells : Array Value) (needle : UInt8) (reverse : Bool)
    (view : liveAt slots src = .ok (.slice cells first stop))
    (value : liveAt slots j = .ok (.octet needle))
    (absent : octetSearchIndex cells first stop needle reverse = none) :
    runOp policy slots mem (.octetFind dst src j reverse) = .ok ⟨false, slots, mem⟩ := by
  simp [runOp, view, value, absent, bind, Except.bind, pure, Except.pure]

end Reference

open Reference

theorem Reference.alloc_frame (raw : runOp policy s mem (.alloc d size) = .ok out) :
    ∃ n, readArg s size = .ok n ∧
      ((out.ok = false ∧ out.slots = s) ∨
       (out.ok = true ∧ ∃ id, out.slots = s.set! d (some (.owner id (Array.replicate n.toNat 0))))) := by
  obtain ⟨n,read,done⟩ := Result.bind_ok raw
  refine ⟨n,read,?_⟩
  unfold newOwner at done
  cases allowance : Reference.request policy mem n.toNat with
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
  cases got : Reference.request policy mem n with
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

theorem Reference.from_words_allocated (raw : runOp policy s mem (.fromWords d items) = .ok out)
    (ok : out.ok = true) :
    ∃ id cells, cells.size = items.length ∧ out.slots = s.set! d (some (.owner id cells)) := by
  have length (xs : List Arg) (ys : List UInt64) (read : xs.mapM (readArg s) = .ok ys) :
      ys.length = xs.length := by
    induction xs generalizing ys with
    | nil => cases read; rfl
    | cons a xs ih =>
      rw [List.mapM_cons] at read
      obtain ⟨_,_,rest⟩ := Result.bind_ok read
      obtain ⟨_,tail,done⟩ := Result.bind_ok rest
      cases done
      simp only [List.length_cons, ih _ tail]
  unfold runOp newOwner at raw
  cases got : Reference.request policy mem items.length with
  | mk allowed fresh =>
    cases allowed <;> simp only [got,Bool.not_true,Bool.not_false,Bool.false_eq_true,↓reduceIte,pure,Except.pure] at raw
    · cases raw; contradiction
    · cases read : items.toArray.mapM (readArg s) <;> simp [read,bind,Except.bind] at raw
      rename_i cells
      subst out
      refine ⟨_,cells,?_,rfl⟩
      rw [Array.mapM_eq_mapM_toList,List.toList_toArray] at read
      cases found : items.mapM (readArg s) <;> simp only [found,Functor.map,Except.map,Except.ok.injEq,reduceCtorEq] at read
      rw [← read,List.size_toArray]
      exact length items _ found

/-- A successful reserve covers the requested length for an owner.
    A buffer reservation changes capacity and does not create live elements. -/
theorem Reference.reserved (raw : runOp policy s mem (.reserve d arg) = .ok out)
    (ok : out.ok = true) (bound : d < s.size) :
    ∃ n, readArg s arg = .ok n ∧
      (match out.slots[d]?.join with
      | some (.owner _ cells) => n.toNat ≤ cells.size
      | some (.buffer ..) | some (.indexed ..) => True
      | _ => False) := by
  obtain ⟨v,live,more⟩ := Result.bind_ok raw
  have atSlot : s[d]?.join = some v := by
    unfold liveAt at live
    split at live <;> simp_all
  cases v <;> try contradiction
  all_goals
    obtain ⟨n,read,done⟩ := Result.bind_ok more
    refine ⟨n,read,?_⟩
    dsimp only at done
    split at done
    · cases done; simp only [atSlot] <;> assumption
    · split at done
      · cases done; contradiction
      · cases done
        simp [bound,Array.set!_eq_setIfInBounds,IndexedBuffer.extend] <;> omega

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

/-- Object access cannot change a neighboring register, on either edge. -/
theorem Reference.object_frame {op : ObjectOp Nat Arg}
    (raw : runOp policy s mem (.object op) = .ok out) (away : i ∉ op.slotWrites) :
    out.slots[i]? = s[i]? := by
  suffices fit : Result.Ensures (fun out : Effect => out.slots[i]? = s[i]?) (objectOp s mem op) by
    unfold Result.Ensures at fit
    exact fit out raw
  cases op <;> simp [ObjectOp.slotWrites, ObjectOp.destination] at away
  all_goals simp only [objectOp]
  all_goals
    repeat' first
      | intro _
      | simp (disch := omega) only [Result.ensures_bind, Result.ensures_pure, Result.ensures_throw,
          Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds_ne]
      | split

theorem Reference.host_field_same (eq : liveAt s x = liveAt s y) :
    runOp policy s mem (.host (.field d x recName field index)) =
      runOp policy s mem (.host (.field d y recName field index)) := by
  simp only [runOp,hostOp,hostResult,HostView.Operation.destination,eq]

theorem Reference.host_get_same (item : liveAt s x = liveAt s y) (index : readArg s i = readArg s j) :
    runOp policy s mem (.host (.get d x i)) = runOp policy s mem (.host (.get d y j)) := by
  simp only [runOp,hostOp,hostResult,HostView.Operation.destination,item,index]

theorem Reference.textEq_same (a : liveAt s x = liveAt s u) (b : liveAt s y = liveAt s v) :
    runOp policy s mem (.host (.textEq x y)) = runOp policy s mem (.host (.textEq u v)) := by
  simp only [runOp,hostOp,hostResult,readByteView,HostView.Operation.destination,a,b]

/-- Host accessors inspect immutable input and can replace only their named destination. -/
theorem Reference.host_frame {h : HostView.Op} (raw : runOp policy s mem (.host h) = .ok out) :
    out.mem = mem ∧ (out.slots = s ∨ ∃ d v, h.destination = some d ∧ out.slots = s.set! d (some v)) := by
  cases result : hostResult s mem h with
  | error err => simp [runOp,hostOp,result,bind,Except.bind] at raw
  | ok pair =>
    obtain ⟨ok,value⟩ := pair
    cases dest : h.destination <;> cases value <;>
      simp [runOp,hostOp,result,dest,bind,Except.bind,pure,Except.pure] at raw <;>
      subst out <;> simp [dest]
    exact Or.inr ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
theorem Reference.run_size (raw : runOp policy s mem op = .ok out) : out.slots.size = s.size := by
  suffices fit : Result.Ensures (fun out : Effect => out.slots.size = s.size) (runOp policy s mem op) by
    unfold Result.Ensures at fit
    exact fit out raw
  cases op
  case' destination access => cases access <;> simp only [runOp, destinationOp]
  case' object access => cases access <;> simp only [runOp, objectOp]
  case alloc d size =>
    simp only [runOp,Result.ensures_bind]
    intro n _
    unfold Result.Ensures
    intro out actual
    exact new_owner_size (policy := policy) (mem := mem) (d := d) (n := n.toNat)
      (init := fun _ => pure (Array.replicate n.toNat 0)) actual
  case fromWords d items =>
    unfold Result.Ensures
    intro out actual
    exact new_owner_size (policy := policy) (mem := mem) (d := d) (n := items.length)
      (init := fun _ => items.toArray.mapM (readArg s)) actual
  case host h =>
    unfold Result.Ensures
    intro result ran
    rcases (Reference.host_frame ran).2 with unchanged | ⟨d,v,_,changed⟩
    · simp [unchanged]
    · simp [changed, size_set]
  all_goals try simp only [runOp,Result.ensures_bind,Result.ensures_pure,Result.ensures_throw]
  all_goals
    iterate 7
      all_goals try intros
      all_goals try simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw,size_set,clear_size,fields_size]
      all_goals try split
  all_goals try solve | simp only [Result.ensures_bind,Result.ensures_pure,Result.ensures_throw,size_set,clear_size,fields_size]
  all_goals exact fold_size (fun s a => by cases a; simp [Array.set!_eq_setIfInBounds]) _ _

-- Generate scalar equations once for all the proofs that unfold this evaluator.
attribute [local simp] Reference.scalarResult

end Vive.Core
