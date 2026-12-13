-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.HostCall
import Vive.Core.Foreign.Storage
import Vive.Surface.Driver.Wire

/-! File and package calls exchange logical JSON values. Reference stores a
    product once and a variant as its tag followed by only the active fields. -/
namespace Vive.Compiler.HostCall
open Core Lean

private def domainLabel (names : String → Option String) (t : Ty) (d : IntDomain) :=
  let range := s!"{d.lo}..={d.hi}"
  let label := match t with
    | .integer i => i.name?.elim (some i.spelling) names
    | _ => some t.spelling
  label.elim range fun n => s!"{n} ({range})"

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

private partial def ofJson (rs : List Record) (names : String → Option String) (name : String) (t : Ty) (v : Json) : Result Reference.Value := do
  if let .array n elem := t then
    let .arr xs := v | throw s!"{name} expects an array"
    unless xs.size == n do throw s!"{name} expects {n} elements"
    return .record (← xs.toList.mapIdxM fun i x => ofJson rs names s!"{name}[{i}]" elem x)
  if let .named id args := t then
    let r := (rs.find? (·.name == id)).get!
    let .obj obj := v | throw s!"{name} expects an object"
    if r.cases.isEmpty then
      let fields ← (r.fieldsAt args).mapM fun f => do
        let some item := Surface.Driver.field? v f.name | throw s!"{name} needs field '{f.name}'"
        ofJson rs names (name ++ "." ++ f.name) f.ty item
      unless obj.size == fields.length do throw s!"{name} contains an unknown field"
      return .record fields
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

/-- A JSON caller cannot construct or open a private layout or retain an owner. -/
def prepareTyped (p : Checked) (root : String) : Result HostEntry := do
  let entry ← prepareHostEntry p root true
  let d := entry.proc.decl
  let objects := d.args.filter fun s => !s.ty.isScalar && !(s.live && s.ty.isMemoryView)
  if !objects.isEmpty then
    let public_ := entry.program.records.filter (·.canOpenFrom none)
    for s in objects do
      unless Foreign.admitsSnapshot public_ s.ty do
        let role := if s.live then s!"input '{d.hostLabel s.name}'" else "result"
        throw s!"{d.location}:1: S_ENTRY: '{d.sourceName}' needs a public copyable {role} for a JSON call"
  return entry

def bindTyped (entry : HostEntry) (inputs : Array Json) (names : String → Option String := fun _ => none) :
    Result (Reference.Slots × Reference.Memory) := do
  let d := entry.proc.decl
  let label := d.hostLabel
  let live := d.args.filter (·.live)
  unless live.length == inputs.size do throw (inputArityError d.sourceName (live.map (label ·.name)) inputs.size)
  entry.bindWith inputs.toList fun s v regions => do
    let s := {s with name := label s.name}
    if s.ty.isScalar || s.ty.isMemoryView then
      let arg ← Argument.ofJson s v names
      return ← arg.input.bindAtom s.ty regions
    return (← ofJson entry.program.records names s.name s.ty v,regions)

/-- A fault unwinds the frame. Earlier writes to borrowed regions survive. -/
def runTyped (entry : HostEntry) (bound : Reference.Slots × Reference.Memory) (fuel := 100000) :
    Result Json := do
  let (stop,mem) ← entry.invoke bound.1 {} fuel bound.2
  let d := entry.proc.decl
  let flags := d.args.filterMap fun s => if s.ty.isByteView then some s.ty.isExclusiveView else none
  let regions := mutableRegions flags (mem.regions.drop entry.program.byteData.size)
  match stop with
  | .fault _ =>
    return Json.mkObj ([("status",toJson "trap")] ++ (if regions.isEmpty then [] else [("mutableBytes",toJson regions)]))
  | .returned ok slots =>
    let args := d.args.zipIdx
    let results := d.hostResults (vacantParams args) (!·.isMemoryView)
    let read := fun (s : Slot) i => do encoded entry.program.records s.ty (← Reference.liveAt slots i)
    let payload ← (if ok then results.yes else results.no).toArray.mapM fun (s,i) => read s i
    let label := d.hostLabel
    let edits ← (args.filter (·.1.hostEdit)).toArray.mapM fun (s,i) => do return (label s.name,← read s i)
    return describe ok payload edits regions

end Vive.Compiler.HostCall
