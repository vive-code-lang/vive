-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Native.Edges
import Vive.Core.Native.GuardedAccess
import Vive.Core.Native.LoopStorage
import Vive.Core.Native.Target
import Vive.Core.Optimize.ZeroConstruction
import Vive.Core.Optimize.RelativeIndices

/-! Typed element access, allocation and transfer in a checked worker. -/
namespace Vive.Core.Native
open Vive.C (Statement go)

/-- Resolve the storage object once, including a borrowed descriptor.
    Its layout determines the element representation and occupancy helpers. -/
structure IndexedStore where
  layout : Layout
  ty : Ty
  elem : Ty
  place : String

def Emitter.indexedStore (e : Emitter) (i : Nat) : Result IndexedStore := do
  let ty ← e.typeAt i
  let elem ← match ty.referent with
    | .destinations t | .cell t | .array _ t | .arrayPrefix _ t
    | .buf t | .slots t | .compact t | .slice t => pure t
    | _ => throw "expected native element storage"
  return ⟨e.layout,ty,elem,e.storagePlace i ty⟩

def storageLength (ty : Ty) (place : String) : String :=
  match ty.referent with
  | .array n _ => toString n
  | .compact _ => "vv_compact_unread(&" ++ place ++ ")"
  | _ => place ++ ".len"

namespace IndexedStore

def cell (s : IndexedStore) (index : String) (readOnly := false) : String :=
  let data := match s.ty.referent with
    | .arrayPrefix .. => s.place ++ ".f0"
    | .compact .. => s.place ++ ".storage"
    | _ => s.place
  -- Keep array subscripts on the declared member. A pointer cast can
  -- hide indexed writes from GCC's analysis of nested worker calls.
  if s.ty.referent matches .array .. | .arrayPrefix .. then s!"{data}.data[{index}]"
  else s.layout.typedCell s.elem data index readOnly

def elementSize (s : IndexedStore) := s!"sizeof({s.layout.ctype s.elem})"

/-- A fresh slice covers the live array, buffer or unread cursor range. -/
def unreadView (s : IndexedStore) (ty : String) : String :=
  let n := storageLength s.ty s.place
  let data := match s.ty.referent with
    | .array .. => s.place ++ ".data"
    | .compact _ => s!"{n} ? (const uint8_t *){s.place}.storage.data + {s.place}.read * {s.elementSize} : NULL"
    | _ => s!"{n} ? {s.place}.data : NULL"
  "VV_LITERAL(" ++ ty ++ "){" ++ data ++ ", " ++ n ++ "}"

def transfer (s : IndexedStore) := s.layout.transfer s.elem

/-- Occupancy tests and updates must use the same representation. -/
def slotCall (s : IndexedStore) (operation : String) (args : List String) :=
  s.layout.slotFunction s.elem operation ++ "(&" ++ s.place ++ ", " ++ String.intercalate ", " args ++ ")"

def bulk (s : IndexedStore) (operation : String) (args : List String) :=
  let args := args ++ [s.elementSize]
  if s.ty.referent matches .slots _ then s.slotCall operation args
  else "vv_buffer_" ++ operation ++ "(&" ++ s.place ++ ", " ++ String.intercalate ", " args ++ ")"

private def present (s : IndexedStore) (idx : Arg) (position : String) : Result String :=
  match s.ty.referent with
  | .cell _ => .ok (if idx matches .lit 0 then "true" else position ++ " == 0")
  | .array .. | .buf _ | .slice _ => .ok (position ++ " < " ++ storageLength s.ty s.place)
  | .slots _ => .ok (s.slotCall "has" [position])
  | _ => .error "expected element storage"

end IndexedStore

def Layout.storeCall (l : Layout) (elem : Ty) (operation place count : String) :=
  l.storeFunction elem operation ++ "(&" ++ place ++ ", " ++ count ++ l.storeArgs elem ++ ")"

def Emitter.reserveStore (e : Emitter) (edges : Edges) (op : Op) (i : Nat) (n : Arg) : Result Statement := do
  let ty ← e.typeAt i
  if ty == .owner then
    let gate := if e.banked then s!"vv_rt_allocation_allowed({e.bank i}, {e.arg n}) && " else ""
    return edges.branch (gate ++ s!"vv_owner_grow(&{e.place i}, {e.arg n})")
  if (ZeroConstruction.emptyStore? op).isSome then
    return edges.assign (e.place i) s!"VV_ZERO({e.layout.ctype ty})"
  let s ← e.indexedStore i
  let operation := match op, ty with
    | .init .., _ => "buffer_init"
    | .sinit .., _ => if e.layout.runStores.contains s.elem then "slots_init_runs" else "slots_init"
    | _, .slots _ => if e.layout.runStores.contains s.elem then "slots_reserve_runs" else "slots_reserve"
    | _, _ => "buffer_reserve"
  return edges.branch (e.layout.storeCall s.elem operation s.place (e.arg n))

def Emitter.allocateOwner (e : Emitter) (edges : Edges) (i : Nat) (count call : String)
    (defaults : List String := []) : Statement :=
  if e.banked then
    let bank := e.bank i
    let test := s!"vv_rt_allocation_allowed({bank}, {count}) && {bank}->next != UINT64_MAX && " ++ call
    edges.guarded test (String.intercalate " " (defaults ++ [s!"vv_issue_owner({bank}, &{e.place i});"]))
  else if defaults.isEmpty then edges.branch call
  else edges.guarded call (String.intercalate " " defaults)

def Emitter.knownCell (e : Emitter) (pc : Nat) (dense : Bool) :=
  e.knownCells.get[pc]?.join.bind (ElementCheck.Claim.decision dense)

private def Emitter.checkedCell (e : Emitter) (pc : Nat) (edges : Edges) (dense : Bool) (test stmt : String) :=
  match e.knownCell pc dense with
  | some true => edges.success stmt
  | some false => go edges.no
  | none => edges.guarded test stmt

def Emitter.borrowCell (e : Emitter) (pc : Nat) (edges : Edges) (dst i : Nat) (idx : Arg)
    (gate : Option (GuardedAccess e.proc e.elisions.descriptors)) : Result Statement := do
  let s ← e.indexedStore i
  let position := e.arg idx
  let next := e.storageNext pc (.borrowCell dst i idx) position
  let bind := next ++ e.place dst ++ " = &" ++ s.cell position true ++ ";"
  if let (.array n _, .lit j) := (s.ty.referent,idx) then
    if j.toNat < n then return edges.success bind
  if Optimizer.Access.scalarSlice s.ty && GuardedAccess.lends e.proc pc i idx gate then return edges.success bind
  return e.checkedCell pc edges (ElementCheck.denseStore s.ty) (←s.present idx position) bind

private def numericWidth? (e : Emitter) (ty : Ty) : Option Nat := do
  let (layout,true) ← (ObjectShape.byteLayoutOf e.graph.records ty).toOption | none
  return layout.size

/-- A typed snapshot lets the C optimizer transfer a small numeric product
    in one lane. Its bytes all belong to initialized, unrestricted leaves.
    The final typed assignment also establishes the type of fresh storage. -/
private def snapshotWrite? (e : Emitter) (ty : Ty) (dst src : String) (exchange : Bool) : Option String := do
  guard (ty matches .named ..)
  guard ([1,2,4,8].contains (← numericWidth? e ty))
  let t := e.layout.ctype ty
  let save := if exchange then s!"{t} old = {dst}; " else ""
  let restore := if exchange then s!" {src} = old;" else ""
  return "{ " ++ save ++ s!"{t} item; (memcpy)(&item, &({src}), sizeof(item)); {dst} = item;" ++ restore ++ " }"

private def restoreCell (e : Emitter) (fact : SlotRestore.Vacancy) (t : Ty) (cell : String) (elem : Nat) :
    Result String := do
  let src := e.place elem
  if fact.resident elem 0 then return ""
  if fact.origins.size > 1 then
    let fields ← concreteFields e.graph t
    let changed := fields.zipIdx.filter fun (_,j) => !fact.resident elem (j+1)
    if changed.length < fields.length then
      let writes := changed.map fun (f,j) =>
        let path := "." ++ e.layout.field t j
        e.layout.transfer f.ty (cell ++ path) (src ++ path)
      return String.intercalate " " writes
  return e.layout.transfer t cell src

/-- Reuse whole elements from a bounded, initialized prefix. A short
    initial run grows by disjoint copies until the source window is full. -/
private def fillWindow (bytes : Nat) (initial : Option Nat) (stores : String) : String :=
  let span := max 1 (16384 / bytes)
  let head := initial.getD span
  let chunk := if initial.isNone then s!"size_t n = count-k < {span} ? count-k : {span};" else
    "size_t n = count-k < k ? count-k : k;\n" ++ s!"if (n > {span}) n = {span};"
  String.intercalate "\n" [
    s!"const size_t width = count < {head} ? count : {head};",stores,
    "for (size_t k = width; k < count; ) {",chunk,
    "(memcpy)(dst+k, dst, n * sizeof value); k += n; }"]

/-- Align the middle to 64 bytes when possible. For eight-byte
    elements, a fixed 128-byte tail lets the vectorizer combine
    the aligned stores in one loop with a rounded bound. -/
private def fillGroups (bytes : Nat) : String :=
  let step := 64 / bytes
  let tail := 2*step
  let group := fun (start : String) (width : Nat) =>
    s!"for (size_t j = 0; j < {width}; ++j) " ++ "{ dst[" ++ start ++ " + j] = value; }"
  let lower := group "0"
  let upper := fun width => group s!"count - {width}" width
  let choose := fun (width : Nat) body rest =>
    String.intercalate "\n" [s!"if (count > {width}) " ++ "{",body,"} else {",rest,"}"]
  let align := s!"const size_t skip = {step} - (((uintptr_t)dst / sizeof(*dst)) % {step});"
  let stores := String.intercalate "\n" <| if bytes == 8 then [
    lower step, group s!"width - {tail}" tail, align,
    s!"for (size_t k = 0; k != (width-skip-1)/{tail}*{tail}; ++k) " ++ "{ dst[skip + k] = value; }"]
  else [group s!"width - {step}" step, align,
    s!"for (size_t k = skip; k < width - {step}; k += {step}) " ++ "{",group "k" step,"}",lower step]
  let full := choose tail (fillWindow bytes none stores) (upper step ++ "\n" ++ lower step)
  let last := lower 4 ++ "\nif (count > 4) { " ++ upper 4 ++ " }"
  let short := (List.range (step.log2 - 3)).foldl (fun rest i =>
    let k := 2^(i+3)
    choose k (lower k ++ "\n" ++ upper k) rest) last
  "if (count < 4) { dst[0] = value; dst[count/2] = value; dst[count-1] = value; } else " ++
    choose step full short

/-- Expose the scalar lanes of a numeric product to the C optimizer.
    Stores still assign a whole typed element. -/
private def fillSnapshot (e : Emitter) (s : IndexedStore) (src : String) : String := Id.run do
  if let .ok members := concreteFields e.graph s.elem then
    if members.all (·.ty.isScalar) then
      let values := members.zipIdx.map fun (_,i) => src ++ "." ++ s.layout.field s.elem i
      return "value = VV_LITERAL(" ++ s.layout.ctype s.elem ++ "){" ++ String.intercalate ", " values ++ "};"
  return s.transfer "value" src

private def fillStores (e : Emitter) (s : IndexedStore) (seed : Nat) : String := Id.run do
  let item := e.place seed
  if let some width := numericWidth? e s.elem then
    if width > 1 then
      let t := s.layout.ctype s.elem
      let narrow := [2,4,8].contains width
      let snapshot := if narrow then s!"(memcpy)(&value, &{item}, sizeof value);" else fillSnapshot e s item
      let fast := if narrow then fillGroups width else
        fillWindow width (some (max 1 (1024/width))) "for (size_t j = 0; j < width; ++j) { dst[j] = value; }"
      return String.intercalate "\n" [snapshot,s!"{t} *restrict dst = (({t} *){s.place}.data) + start;",
        "#if " ++ Target.speed,fast,"#else","size_t n = count; do { *dst++ = value; } while (--n);","#endif"]
  let store := s.transfer (s.cell "start + j") "value"
  return s.transfer "value" item ++ "\nfor (size_t j = 0; j < count; ++j) { " ++ store ++ " }"

/-- Freeze the seed and both endpoints before the first store. Only
    growth changes the descriptor, after initializing every new cell. -/
def Emitter.fillBuffer (e : Emitter) (edges : Edges) (buf : Nat)
    (first : Option Arg) (stop : Arg) (seed : Nat) : Result Statement := do
  let s ← e.indexedStore buf
  let len := s.place ++ ".len"
  let hi := e.arg stop
  let lo := (first.map e.arg).getD len
  let fit := s!"{hi} <= {s.place}.cap"
  let fit := if first.isNone then fit else s!"{lo} <= {hi} && {lo} <= {len} && {fit}"
  let body := [s!"if ({lo} < {hi}) " ++ "{",
    s!"const size_t start = {lo}, end = {hi}, count = end - start;",
    s!"{s.layout.ctype s.elem} value;", fillStores e s seed,
    s!"if ({len} < end) {len} = end;", "}"]
  return edges.guarded fit (String.intercalate "\n" body)

def Emitter.bufferPut (e : Emitter) (pc : Nat) (edges : Edges) (i elem : Nat) : Result Statement := do
  let s ← e.indexedStore i
  let place := s.cell (s.place ++ ".len++")
  let item := e.place elem
  let store := (snapshotWrite? e s.elem place item false).getD (s.transfer place item)
  let check := edges.guarded (s.place ++ ".len < " ++ s.place ++ ".cap")
  if s.elem matches .named .. | .array .. then
    if let some (.input src) := e.proc.graph.valueAt? pc elem then
      if (e.zeroInputs.get[e.proc.decl.name]?).any (·.contains src) &&
          (ObjectShape.byteLayoutOf e.graph.records s.elem).toOption.any Prod.snd then
        let init := s!"{place} = VV_ZERO({e.layout.ctype s.elem});"
        return Statement.target Target.speed (check init) (check store)
  return check store

def Emitter.exchangeCell (e : Emitter) (pc : Nat) (edges : Edges) (i : Nat) (idx : Arg) (elem : Nat) :
    Result Statement := do
  let s ← e.indexedStore i
  let position := e.arg idx
  let cell := s.cell position
  let item := e.place elem
  let test := position ++ " < " ++ storageLength s.ty s.place
  if e.writtenPrefixes.get.contains pc then return edges.guarded test (s.transfer cell item)
  let unchanged := if s.elem matches .named .. then e.unchangedFields.get.getD pc {} else {}
  if unchanged.isEmpty then
    if let some value := snapshotWrite? e s.elem cell item true then return edges.guarded test value
  return edges.guarded test (← e.layout.exchange e.graph s.elem cell item unchanged)

def Emitter.swapCells (e : Emitter) (pc : Nat) (edges : Edges) (i : Nat) (left right : Arg) : Result Statement := do
  let s ← e.indexedStore i
  let x := e.arg left
  let y := e.arg right
  let len := s.place ++ ".len"
  let absolute := s!"{x} < {len} && {y} < {len}"
  let test := match RelativeIndices.span? e.proc e.valueInputs pc left right with
    | none => absolute
    | some (base,count) =>
      let first := e.arg base
      let size := e.arg count
      s!"({first} <= {len} && {size} <= {len} - {first} && {x} - {first} < {size} && {y} - {first} < {size}) || ({absolute})"
  return edges.guarded test (← e.layout.exchange e.graph s.elem (s.cell x) (s.cell y))

def Emitter.slotPut (e : Emitter) (pc : Nat) (edges : Edges) (i : Nat) (idx : Arg) (elem : Nat) :
    Result Statement := do
  let s ← e.indexedStore i
  let pos := e.arg idx
  let cell := s.cell pos
  let write := s.transfer cell (e.place elem)
  if e.layout.runStores.contains s.elem then
    return edges.guarded s!"vv_slots_change_one(&{s.place}, {pos}, true)" write
  let occupy := s.slotCall "occupy" [pos] ++ ";"
  if let some v := e.restores.get[pc]?.join then
    let retained ← restoreCell e v s.elem cell elem
    return edges.success (if retained.isEmpty then occupy else retained ++ " " ++ occupy)
  return edges.guarded (s.slotCall "vacant" [pos]) (write ++ " " ++ occupy)

def Emitter.slotTake (e : Emitter) (pc : Nat) (edges : Edges) (i : Nat) (idx : Arg) (elem : Nat) :
    Result Statement := do
  let s ← e.indexedStore i
  let pos := e.arg idx
  let read := s.transfer (e.place elem) (s.cell pos)
  if e.layout.runStores.contains s.elem then
    return edges.guarded s!"vv_slots_change_one(&{s.place}, {pos}, false)" read
  return e.checkedCell pc edges false (s.slotCall "has" [pos]) (read ++ " " ++ s.slotCall "vacate" [pos] ++ ";")

def Emitter.slotMove (e : Emitter) (edges : Edges) (src : Nat) (x : Arg) (dst : Nat) (y : Arg) :
    Result Statement := do
  let a ← e.indexedStore src
  let b ← e.indexedStore dst
  let i := e.arg x
  let j := e.arg y
  let test := a.slotCall "has" [i] ++ " && " ++ b.slotCall "vacant" [j]
  let move := a.transfer (b.cell j) (a.cell i)
  return edges.guarded test (move ++ " " ++ b.slotCall "occupy" [j] ++ "; " ++ a.slotCall "vacate" [i] ++ ";")

def Emitter.destination (e : Emitter) (edges : Edges) : DestinationOp Nat Arg → Result Statement
  | .prepare dst n => do
    let s ← e.indexedStore dst
    return edges.branch (e.layout.storeCall s.elem "slots_init" s.place (e.arg n))
  | .claim ticket view index =>
    return edges.branch s!"vv_destination_claim({e.place view}, {e.arg index}, &{e.place ticket})"
  | .fill view ticket item => do
    let s ← e.indexedStore view
    return edges.success (s.transfer (s.cell (e.place ticket)) (e.place item))
  | .cancel view ticket =>
    return edges.success s!"vv_destination_cancel({e.place view}, {e.place ticket});"
  | .finish dst pool =>
    return edges.assign (e.place dst) s!"vv_destinations_finish({e.place pool})"

end Vive.Core.Native
