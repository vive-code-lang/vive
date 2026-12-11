-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Reference.Operands
import Vive.Core.ByteLayout
import Vive.Core.IndexedBuffer.Operations

/-! Evaluate byte and object views, including loan creation and restoration. -/
namespace Vive.Core.Reference

def equalInteger : Value → Value → Bool
  | .word x, .word y => x == y
  | .octet x, .octet y => x == y
  | _, _ => false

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

private def matchesOctet (cells : Array Value) (atByte : Nat) (needle : UInt8) : Bool :=
  match cells[atByte]? with
  | some (.octet b) => b == needle
  | _ => false

def octetSearchIndex (cells : Array Value) (first stop : Nat) (needle : UInt8) (reverse : Bool) :
    Option Nat :=
  IndexedBuffer.findIndex? (fun i => matchesOctet cells (first+i) needle) reverse 0 (stop - first)

/-- Every result is inside the borrowed interval and selects the requested value. -/
theorem octetSearch_hit (hit : octetSearchIndex cells first stop needle reverse = some i) :
    i < stop - first ∧ cells[first+i]? = some (.octet needle) := by
  rw [octetSearchIndex,IndexedBuffer.findIndex?_eq,← List.range_eq_range'] at hit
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

end Vive.Core.Reference
