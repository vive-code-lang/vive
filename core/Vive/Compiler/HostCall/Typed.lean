-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Indexed.Monadic
import Vive.Compiler.HostCall
import Vive.Core.Foreign.Storage
import Vive.Core.IR.RecordIndex
import Vive.Surface.Driver.CallJson

/-! File and package calls exchange logical JSON values. Reference stores a
    product once and a variant as its tag followed by only the active fields. -/
namespace Vive.Compiler.HostCall
open Core Lean

/-- A snapshot of the first record needs no index. Share the lookup across
    nested fields and rows as soon as a second declaration is needed. -/
@[inline] private def recordFor (index : Thunk (RecordIndex rs)) (key : String) : Record := Id.run do
  if let r :: _ := rs then
    if r.name == key then return r
  return (index.get.val key).get!

def Argument.ofJson (s : Slot) (v : Json) (names : String → Option String := fun _ => none) : Result Argument :=
  match s.ty.intDomain? with
  | some d =>
    match Surface.Driver.inputInteger? v with
    | some n =>
      if d.contains n then .ok ⟨s.name,.word d.rep (intWord n)⟩
      else .error s!"{s.name}: {n} is outside {domainLabel names s.ty d}"
    | none => .error s!"{s.name} expects an integer. In JSON, quote only integers outside ±(2^53−1)."
  | none =>
    if s.ty == .boolean then
      match v with
      | .bool b => .ok ⟨s.name,.boolean b⟩
      | _ => .error s!"{s.name} expects true or false"
    else
      Argument.prepare s <| match v with
      | .str t => t
      -- JsonNumber can render 0e-100 as 0.e-90.
      | .num ⟨0,_⟩ => "0"
      | _ => v.compress

private def snapshotShape : Ty → Ty
  | .ref elem | .slice elem | .view _ elem => elem
  | .host (.record id) => .named id []
  | .host (.slice e) => .host e.type
  | t => t

/-- Build the Reference value and append any borrowed regions in one pass. -/
private abbrev InputM := StateT (Array ByteArray) Result

private partial def ofJson (index : Thunk (RecordIndex rs)) (names : String → Option String) (name : String)
    (t : Ty) (v : Json) : InputM Reference.Value := do
  if t matches .ref _ | .host (.record _) then
    return .reference (← ofJson index names name (snapshotShape t) v)
  if t matches .slice _ | .host (.slice _) then
    let .arr xs := v | throw s!"{name} expects an array"
    let elem := snapshotShape t
    let items ← xs.mapIdxM fun i x => ofJson index names s!"{name}[{i}]" elem x
    return .slice items 0 items.size
  if let .array n elem := t then
    let .arr xs := v | throw s!"{name} expects an array"
    unless xs.size == n do throw s!"{name} expects {n} elements"
    return .record (← xs.toList.mapIdxM fun i x => ofJson index names s!"{name}[{i}]" elem x)
  if let .named id args := t then
    let r := recordFor index id
    let .obj obj := v | throw s!"{name} expects an object"
    if r.cases.isEmpty then
      let fields := r.fieldsAt args
      let values ← fields.mapM fun f => do
        let some item := Surface.Driver.field? v f.name | throw s!"{name} needs field '{f.name}'"
        ofJson index names (name ++ "." ++ f.name) f.ty item
      unless obj.size == fields.length do throw s!"{name} contains an unknown field"
      return .record values
    let some (.str label) := Surface.Driver.field? v "tag" | throw s!"{name} expects a variant tag"
    let some tag := r.cases.findIdx? (·.1 == label) |
      throw <| s!"{name} has no case '{label}'. Expected one of " ++ ", ".intercalate (r.cases.map Prod.fst)
    let some (.arr items) := Surface.Driver.field? v "payload" | throw s!"{name} expects a payload array"
    unless obj.size == 2 do throw s!"{name} contains an unknown field"
    let fields := r.caseFields args tag
    unless fields.length == items.size do throw s!"{name}.{label} expects {fields.length} fields"
    let values ← fields.mapIdxM fun i (f,_) =>
      ofJson index names s!"{name}.{label}[{i}]" f.ty items[i]!
    return .record (.word tag.toUInt64 :: values)
  if t == .host .text then
    let .str text := v | throw s!"{name} expects text"
    return ← (HostInput.text text).bindAtom t
  let arg ← Argument.ofJson {name,ty := t} v names
  arg.bind rs t

/-- The probe may open public snapshots with a concrete C layout. -/
def objectShape (rs : List Record) (t : Ty) (input : Bool) : Result ObjectShape := do
  let records := Foreign.snapshotRecords rs input
  unless Foreign.admitsSnapshot records t do
    throw s!"use an external oracle for {t.spelling} {if input then "inputs" else "results"}"
  ObjectShape.ofType records t

def prepare (p : Checked) (root : String) (inputs : List String)
    (names : String → Option String := fun _ => none) : Result HostCall :=
  let index := RecordIndex.prepare p.records
  prepareWith p root inputs fun s x => do
    unless s.ty matches .array .. | .named .. | .ref .. | .slice .. do return ← Argument.prepare s x names
    let shape ← objectShape p.records (snapshotShape s.ty) true
    let json ← (JsonInput.parse x).mapError fun why => s!"{s.name}: {why}"
    let (v,_) ← ofJson index names s.name s.ty json #[]
    return ⟨s.name,.object shape v⟩

/-- Encode an ABI carrier so a JSON reader can return it without losing bits. -/
def scalarJson (t : Ty) (bits : UInt64) : Json :=
  if t == .boolean then .bool (bits == 1)
  else if t matches .fp _ then .str s!"bits:{bits.toNat}"
  else Surface.Driver.integerJson (t.hostResultRep?.get!.decode bits)

/-- A typed window counts elements but starts at a byte offset. -/
private def windowText (rs : List Record) (mem : Reference.Memory) (t : Ty)
    (view : Reference.ByteView) : Result String := do
  let data := mem.regions[view.region]!
  if t == .host .text then
    return String.fromUTF8! (data.extract view.start (view.start + view.length))
  let size ← windowStride rs t
  return data.foldl ByteLiterals.appendHexByte "hex:" view.start (view.start + view.length*size)

/-- Serialize selected values before releasing their backing. -/
partial def encoded (index : Thunk (RecordIndex rs)) (mem : Reference.Memory) (t : Ty)
    (v : Reference.Value) : Result Json := do
  if let some bits := Reference.ObjectCodec.raw? v then return scalarJson t bits
  if let .byteView view := v then return .str (← windowText rs mem t view)
  if let .reference x := v then return ← encoded index mem (snapshotShape t) x
  if let .slice xs first stop := v then
    let elem := snapshotShape t
    let append (items : Array Json) x := do return items.push (← encoded index mem elem x)
    return .arr (← xs.foldlM append (Array.emptyWithCapacity (stop - first)) first stop)
  if let .span words := v then
    let items := words.foldl (fun (s : String) n => (if s.isEmpty then s else s.push ',') ++ toString n.toNat) ""
    return .str ("span:" ++ items)
  let .record fields := v | throw "expected a public inline value"
  if let .array _ elem := t then return .arr (← fields.toArray.mapM (encoded index mem elem))
  let .named id args := t | throw "expected a nominal value"
  let r := recordFor index id
  if r.cases.isEmpty then
    return Json.mkObj (← Analysis.Indexed.mapPairsM (r.fieldsAt args) fields fun _ f x => do
      return (f.name,← encoded index mem f.ty x))
  let .word n :: vs := fields | throw "expected a variant tag"
  let payload ← Analysis.Indexed.mapPairsM (r.caseFields args n.toNat) vs fun _ (f,_) x => encoded index mem f.ty x
  return Json.mkObj [("tag",toJson r.cases[n.toNat]!.1),("payload",.arr payload.toArray)]

/-- A JSON caller cannot construct or open a private layout or retain an owner. -/
def prepareTyped (p : Checked) (root : String)
    (select := fun p n => lowerKeys p n) : Result HostEntry := do
  let entry ← prepareHostEntry p root true select
  let d := entry.proc.decl
  let objects := d.args.filter fun s =>
    !(s.ty.isScalar || s.ty.isMemoryView || s.ty.isHostBorrow || s.ty == .slice .bytes)
  if !objects.isEmpty then
    let incoming := Foreign.snapshotRecords entry.program.records (input := true)
    let returned := Foreign.snapshotRecords entry.program.records (input := false)
    for s in objects do
      let records := if s.live then incoming else returned
      unless Foreign.admitsSnapshot records (snapshotShape s.ty) do
        let role := if s.live then s!"input '{d.hostLabel s.name}'" else "result"
        throw s!"{d.location}:1: S_ENTRY: '{d.sourceName}' needs a public copyable {role} for a JSON call"
  return entry

private def bindInputs (entry : HostEntry) (inputs : List α) (names : String → Option String)
    (atom : Slot → α → Result Argument) (object : α → Result Json) :
    Result (Reference.Slots × Reference.Memory) := do
  let d := entry.proc.decl
  let label := d.hostLabel
  let live := d.args.filter (·.live)
  unless live.length == inputs.length do throw (inputArityError d.sourceName (live.map (label ·.name)) inputs.length)
  let index := RecordIndex.prepare entry.program.records
  entry.bindWith inputs fun s v regions => do
    let s := {s with name := label s.name}
    if s.ty.isScalar || s.ty.isView then
      return ← (← atom s v).bind entry.program.records s.ty regions
    let json ← (object v).mapError fun why => s!"{s.name}: {why}"
    ofJson index names s.name s.ty json regions

def bindTyped (entry : HostEntry) (inputs : Array Json) (names : String → Option String := fun _ => none) :=
  bindInputs entry inputs.toList names (fun s v => Argument.ofJson s v names) Except.ok

def bindPositional (entry : HostEntry) (inputs : List String) (names : String → Option String) :=
  bindInputs entry inputs names (fun s text => Argument.prepare s text names) JsonInput.parse

private def observed (entry : HostEntry) (mem : Reference.Memory) (slots : Reference.Slots)
    (ok positional : Bool) (results : HostResults) (label : String → String)
    (editable : List (Slot × Nat)) (regions : Array (Array Nat)) : Result Observation := do
  let index := RecordIndex.prepare entry.program.records
  let read := fun (s : Slot) i => do
    if positional then
      if let some rep := s.ty.hostResultRep? then
        return toJson (rep.decode (← Reference.readScalar slots i))
    encoded index mem s.ty (← Reference.liveAt slots i)
  let payload ← (if ok then results.yes else results.no).toArray.mapM fun (s,i) => read s i
  let edits ← editable.toArray.mapM fun (s,i) => do return (label s.name,← read s i)
  return ⟨ok,payload,edits,regions⟩

def observe (abi : HostCall) (entry : HostEntry) (stop : Reference.Machine.Stop)
    (mem : Reference.Memory) : Result Observation := do
  match stop with
  | .fault why => throw why
  | .returned ok slots =>
    let writable := abi.arguments.filterMap (·.byteRegion)
    let regions := writable.zipIdx.filterMap fun (edit,i) =>
      if edit then some (mem.regions[entry.program.byteData.size+i]!.data.map UInt8.toNat) else none
    observed entry mem slots ok true abi.results abi.label abi.edits regions.toArray

/-- A fault unwinds the frame. Earlier writes to borrowed regions survive. -/
def runTyped (entry : HostEntry) (bound : Reference.Slots × Reference.Memory) (fuel := 100000)
    (policy : RunPolicy := {}) (positional := false) : Result Json := do
  let d := entry.proc.decl
  -- Nested host strings also occupy byte regions. Remember each mutable input's own region.
  let args := d.args.zipIdx
  let outputs := args.filterMap fun (s,i) => do
    guard s.ty.isExclusiveView
    let .byteView view ← bound.1[i]! | none
    return view.region
  let (stop,mem) ← entry.invoke bound.1 policy fuel bound.2
  let regions := outputs.toArray.map fun r => mem.regions[r]!.data.map UInt8.toNat
  match stop with
  | .fault why =>
    if positional then throw why
    return Json.mkObj ([("status",toJson "trap")] ++ (if regions.isEmpty then [] else [("mutableBytes",toJson regions)]))
  | .returned ok slots =>
    -- Every JSON result is independent, even a take returned in its original slot.
    let results := d.hostResults (vacantParams args) (fun _ => true)
    return toJson (← observed entry mem slots ok positional results d.hostLabel
      (args.filter (·.1.hostEdit)) regions)

end Vive.Compiler.HostCall
