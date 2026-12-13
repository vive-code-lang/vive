-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Core.ByteLiterals.Hex
import Vive.Core.Foreign.Storage
import Vive.Surface.Driver.CallJson

/-! File and package calls exchange logical JSON values. Reference stores a
    product once and a variant as its tag followed by only the active fields. -/
namespace Vive.Compiler.HostCall
open Core Lean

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

private def fieldsOfJson (name : String) (v : Json) (fields : List Core.Field)
    (read : String → Ty → Json → Result α) : Result (List α) := do
  let .obj obj := v | throw s!"{name} expects an object"
  let values ← fields.mapM fun f => do
    let some item := Surface.Driver.field? v f.name | throw s!"{name} needs field '{f.name}'"
    read (name ++ "." ++ f.name) f.ty item
  unless obj.size == fields.length do throw s!"{name} contains an unknown field"
  return values

/-- Build immutable snapshots in declaration order for the host-value binder. -/
private partial def hostInput (rs : List Record) (name : String) (t : Ty) (v : Json) : Result HostInput := do
  match t with
  | .host .text =>
    let .str text := v | throw s!"{name} expects text"
    return .text text
  | .host (.slice e) =>
    let .arr xs := v | throw s!"{name} expects an array"
    return .slice (← xs.toList.mapIdxM fun i x => hostInput rs s!"{name}[{i}]" (.host e.type) x)
  | .host (.record id) =>
    let r := (rs.find? (·.name == id)).get!
    return .record id (← fieldsOfJson name v r.fields (hostInput rs))
  | _ => return (← Argument.ofJson {name,ty := t} v).input

private partial def ofJson (rs : List Record) (names : String → Option String) (name : String) (t : Ty) (v : Json) : Result Reference.Value := do
  if let .ref elem := t then
    return .reference (← ofJson rs names name elem v)
  if let .slice elem := t then
    let .arr xs := v | throw s!"{name} expects an array"
    let items ← xs.mapIdxM fun i x => ofJson rs names s!"{name}[{i}]" elem x
    return .slice items 0 items.size
  if let .array n elem := t then
    let .arr xs := v | throw s!"{name} expects an array"
    unless xs.size == n do throw s!"{name} expects {n} elements"
    return .record (← xs.toList.mapIdxM fun i x => ofJson rs names s!"{name}[{i}]" elem x)
  if let .named id args := t then
    let r := (rs.find? (·.name == id)).get!
    if r.cases.isEmpty then
      return .record (← fieldsOfJson name v (r.fieldsAt args) (ofJson rs names))
    let .obj obj := v | throw s!"{name} expects an object"
    let some (.str label) := Surface.Driver.field? v "tag" | throw s!"{name} expects a variant tag"
    let some tag := r.cases.findIdx? (·.1 == label) |
      throw <| s!"{name} has no case '{label}'. Expected one of " ++ ", ".intercalate (r.cases.map Prod.fst)
    let some (.arr items) := Surface.Driver.field? v "payload" | throw s!"{name} expects a payload array"
    unless obj.size == 2 do throw s!"{name} contains an unknown field"
    let fields := r.caseFields args tag
    unless fields.length == items.size do throw s!"{name}.{label} expects {fields.length} fields"
    let values ← (fields.zip items.toList).mapIdxM fun i ((f,_),item) =>
      ofJson rs names s!"{name}.{label}[{i}]" f.ty item
    return .record (.word tag.toUInt64 :: values)
  let arg ← Argument.ofJson {name,ty := t} v names
  return (← arg.input.bindAtom t #[]).1

/-- Encode an ABI carrier so a JSON reader can return it without losing bits. -/
def scalarJson (t : Ty) (bits : UInt64) : Json :=
  if t == .boolean then .bool (bits == 1)
  else if t matches .fp _ then .str s!"bits:{bits.toNat}"
  else Surface.Driver.integerJson (t.hostResultRep?.get!.decode bits)

private partial def encoded (rs : List Record) (t : Ty) (v : Reference.Value) : Result Json := do
  if let some bits := Reference.ObjectCodec.raw? v then return scalarJson t bits
  let .record fields := v | throw "expected a public inline value"
  if let .array _ elem := t then return .arr (← fields.toArray.mapM (encoded rs elem))
  let .named id args := t | throw "expected a nominal value"
  let r := (rs.find? (·.name == id)).get!
  if r.cases.isEmpty then
    return Json.mkObj (← ((r.fieldsAt args).zip fields).mapM fun (f,x) => do
      return (f.name,← encoded rs f.ty x))
  let .word n :: vs := fields | throw "expected a variant tag"
  let payload ← ((r.caseFields args n.toNat).zip vs).mapM fun ((f,_),x) => encoded rs f.ty x
  return Json.mkObj [("tag",toJson r.cases[n.toNat]!.1),("payload",.arr payload.toArray)]

private def snapshotShape : Ty → Ty
  | .ref elem | .slice elem | .view _ elem => elem
  | t => t

/-- A JSON caller cannot construct or open a private layout or retain an owner. -/
def prepareTyped (p : Checked) (root : String) : Result HostEntry := do
  let entry ← prepareHostEntry p root true
  let d := entry.proc.decl
  let objects := d.args.filter fun s => !s.ty.isScalar && !(s.ty.isMemoryView || s.ty.isHostBorrow)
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
  entry.bindWith inputs fun s v regions => do
    let s := {s with name := label s.name}
    if let .view writable elem := s.ty then
      let carrier := if writable then Ty.mutbytes else Ty.bytes
      let .bytes data _ := (← atom {s with ty := carrier} v).value | throw s!"{s.name} expects bytes"
      let stride := (← ObjectShape.layoutOf entry.program.records elem).size
      unless data.size % stride == 0 do
        throw s!"{s.name} needs whole {stride}-byte elements"
      return (.byteView ⟨regions.size,0,data.size / stride⟩,regions.push data)
    if s.ty.isScalar || s.ty.isMemoryView then
      return ← (← atom s v).input.bindAtom s.ty regions
    let json ← (object v).mapError fun why => s!"{s.name}: {why}"
    if s.ty.isHostBorrow then
      let input ← hostInput entry.program.records s.name s.ty json
      return ← bindHostInput entry.program s.ty input regions
    return (← ofJson entry.program.records names s.name s.ty json,regions)

def bindTyped (entry : HostEntry) (inputs : Array Json) (names : String → Option String := fun _ => none) :=
  bindInputs entry inputs.toList names (fun s v => Argument.ofJson s v names) Except.ok

def bindPositional (entry : HostEntry) (inputs : List String) (names : String → Option String) :=
  bindInputs entry inputs names (fun s text => Argument.prepare s text names) JsonInput.parse

/-- Observe the selected loan before releasing its backing. A typed window
    counts elements but starts at a byte offset. -/
private def snapshot (rs : List Record) (mem : Reference.Memory) (t : Ty) (v : Reference.Value) :
    Result Json := do
  match v with
  | .reference x => encoded rs (snapshotShape t) x
  | .slice xs first stop =>
    let append (items : Array Json) x := do return items.push (← encoded rs (snapshotShape t) x)
    return .arr (← xs.foldlM append (Array.emptyWithCapacity (stop - first)) first stop)
  | .byteView view =>
    let size ← match t with
      | .view _ elem => (ObjectShape.layoutOf rs elem).map (·.size)
      | _ => pure 1
    let data := mem.regions[view.region]!
    return .str (data.foldl ByteLiterals.appendHexByte "hex:" view.start (view.start + view.length * size))
  | _ => encoded rs t v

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
    let results := d.hostResults (vacantParams args) (!·.isBorrowed)
    let read := fun (s : Slot) i => do
      if positional then
        if let some rep := s.ty.hostResultRep? then
          return toJson (rep.decode (← Reference.readScalar slots i))
      snapshot entry.program.records mem s.ty (← Reference.liveAt slots i)
    let payload ← (if ok then results.yes else results.no).toArray.mapM fun (s,i) => read s i
    let label := d.hostLabel
    let edits ← (args.filter (·.1.hostEdit)).toArray.mapM fun (s,i) => do return (label s.name,← read s i)
    return describe ok payload edits regions

end Vive.Compiler.HostCall
