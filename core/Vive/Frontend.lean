import Vive.Frontend.Body
import Vive.Frontend.Inputs
import Vive.Frontend.Layouts
import Vive.Source.Module
import Vive.Core.Syntax.Variants
import Vive.Core.Aliases
import Vive.Core.ByteFields
import Vive.Core.ByteMap
import Vive.Core.LayoutFamilies
import Vive.Core.LiteralTable
import Vive.Core.SourceScope
import Vive.Core.Syntax.RawProc

/-! Resolve a linked Core program. Each procedure has one signature, one lexical
    scope and one body, including its data operations and library grants. -/
namespace Vive.Frontend

open Vive.Core

open Vive.SourceSlots (identifier)
open Vive.Core.Syntax (RawProc)

open Header (Resolve slot distinct)

private def typeName (name : String) : Result String := do
  let name ← identifier name
  if reservedTypeName name then throw s!"reserved type name '{name}'"
  return name

structure RecordSource where
  location : String
  origin : String
  name : String
  params : List String
  fields : List String
  isPrivate : Bool
  isResource : Bool
  isHostOwned : Bool
  isHostView : Bool
  isVariant : Bool
  openCases : Bool
  mobile : Bool

def RecordSource.header (origin : String) (ln : Line) : Result RecordSource := do
  let (isPrivate,mobile,words) := Vive.Source.recordModifiers ln.words
  let kind :: raw :: fields := words | throw "expected a record or resource declaration"
  let isResource := kind == "resource"
  let isHostOwned := kind == "opaque"
  let (name, params) ← declaredName raw
  discard <| typeName name
  if isHostOwned && (!params.isEmpty || !fields.isEmpty) then
    throw "an opaque host type is concrete and has no source fields"
  return ⟨ln.location, origin, name, params, fields, isPrivate, isResource, isHostOwned, kind == "host", kind == "variant", ln.words.head? == some "sealed", mobile⟩

def RecordSource.declaration (resolve : Resolve) (r : RecordSource) : Result Record := do
  if let "vtable" :: methods := r.fields then
    unless r.params.isEmpty && !r.isResource && !r.isVariant && !r.isHostView && !r.mobile do
      throw "an open interface descriptor is a concrete borrowed record"
    let vtable ← (Syntax.Variants.alternatives methods).mapM fun words => do
      let member :: args := words | throw "expected an interface member"
      let slots ← args.mapM (slot resolve [] r.location)
      return (← identifier member,slots.map fun s => (s.ty,s.live))
    return {name := r.name,origin := r.origin,isPrivate := r.isPrivate,fields := [],vtable}
  let members := Vive.Source.recordMembers r.fields
  if (r.isHostView || r.isHostOwned || r.isVariant) && (members.reprC || members.alignment.isSome || members.allocator.isSome) then
    throw "layout declarations apply to ordinary records"
  let alignment ← members.alignment.mapM fun text => do
    let some n := text.toNat? | throw "expected a power-of-two alignment"
    unless n > 0 && (n &&& (n-1)) == 0 do throw "expected a power-of-two alignment"
    pure n
  let anchor ← members.anchor.mapM (resolve r.params)
  let anchorField ← members.viaField.mapM identifier
  let pairedFields ← members.paired.mapM fun (a,b) => do pure (← identifier a, ← identifier b)
  let tokens := members.fields
  let suffix := members.derives
  let derives ← suffix.drop 1 |>.mapM fun
    | "copy" => pure ValueUse.duplicate
    | "forget" => pure ValueUse.forget
    | "share" => pure ValueUse.share
    | n => throw s!"unknown derived use '{n}'"
  if !suffix.isEmpty && (derives.isEmpty || derives.eraseDups.length != derives.length) then
    throw "expected distinct operations after derive"
  if r.isVariant then
    let mut cases := #[]
    let mut members := #[]
    let mut tags : Std.HashSet String := {}
    let tokens := if tokens.head? == some "=" then tokens.drop 1 else tokens
    for words in Syntax.Variants.alternatives tokens do
      let arm :: payload := words | throw "expected a named alternative"
      let arm ← identifier arm
      if tags.contains arm then throw s!"duplicate case '{arm}'"
      tags := tags.insert arm
      let fs ← payload.mapM (slot resolve r.params r.location)
      distinct "payload field" (fs.map (·.name))
      unless fs.all (fun f => f.live && f.origins.isNone) do throw "a variant payload must be initialized"
      for f in fs do members := members.push {f.toField with name := arm ++ "." ++ f.name}
      cases := cases.push (arm,fs.length)
    return {
      name := r.name, params := r.params, fields := members.toList, cases := cases.toList, derives := derives, openCases := r.openCases
      origin := r.origin, isPrivate := r.isPrivate, anchor, anchorField, pairedFields }
  let mut fields := #[]
  let mut readable := #[]
  let mut markers : List String := []
  for token in tokens do
    if token == "read" || token == "order" then
      if markers.contains token then throw s!"'{token}' must precede a field"
      markers := token :: markers
    else
      let s ← slot resolve r.params r.location token
      if s.origins.isSome then throw "only borrowed results can declare a borrow source"
      unless s.live do throw s!"record field '{s.name}' cannot be vacant"
      fields := fields.push { s.toField with isOrderField := markers.contains "order" }
      if markers.contains "read" then readable := readable.push s.name
      markers := []
  if let mark :: _ := markers then throw s!"'{mark}' must precede a field"
  distinct "record field" (fields.toList.map (·.name))
  return { name := r.name, params := r.params, fields := fields.toList, origin := r.origin,
           isPrivate := r.isPrivate, isResource := r.isResource, isHostOwned := r.isHostOwned, isHostView := r.isHostView,
           allocator := members.allocator.map (fun (allocate,release) => {allocate,release})
           alignment, reprC := members.reprC, readableFields := readable.toList, anchor, anchorField, pairedFields, derives, mobile := r.mobile }

private def providerEffect (p : Proc) (nowait : Bool) (spec : String) : Result Core.Effects.Provider := do
  if spec == "pure" then return ⟨"pure",none,.immediate,none⟩
  let arg := fun (name : String) => do
    let some i := p.args.findIdx? (·.name == name) | throw s!"unknown provider operand '{name}'"
    return i
  let [label,subject] := spec.splitOn "@" | throw "expected effect@input"
  unless label != "pure" && (label.splitOn ".").all (Identifier.valid ·) do throw s!"invalid effect '{label}'"
  let kind := Core.Effects.Wait.parse label
  if nowait && kind != .unknown then throw "a protocol transition defines its own wait behavior"
  let (slot,mode) ← match subject.splitOn ":" with
    | [id] => pure (← arg id, none)
    | [id,flag] => pure (← arg id, some (← arg flag))
    | _ => throw "expected effect@slot or effect@slot:wait"
  let target := p.args[slot]!
  if kind == .newLock || kind == .open then
    unless target.ty == .word && p.isFreshSuccessResult target do throw "creation requires a fresh word identity"
  else if kind != .unknown then
    unless target.live && target.ty == .word do throw "a protocol transition requires a live word identity"
  if let some i := mode then
    unless (kind == .lock || kind == .send || kind == .receive) && p.args[i]!.live && p.args[i]!.ty == .word do
      throw "a wait mode requires a lock or channel operation and a live word"
  return ⟨label, some slot, if nowait then .immediate else kind, mode⟩

def rawSignature (raw : RawProc) : Result Vive.Source.Signature :=
  match raw.frame with
  | some signature => .ok signature
  | none => problemAt raw.header.location (Vive.Source.Signature.parse raw.sig)

def decorate (raw : RawProc) (p : Proc) : Proc :=
  let kind := if raw.isMethod then "method" else "proc"
  let modifiers := raw.header.words.drop (raw.header.words.idxOf kind + 2)
  let deadlockFree := (modifiers.dropWhile (· == "cold")).head? == some "deadlock_free"
  {p with
    deadlockFree,
    sourceName := raw.sourceName?.getD p.name, sourceSlots := raw.sourceSlots
    cold := raw.cold, policyDefault := raw.header.words.head? == some "policy"}

def procedure (resolve : Resolve) (records : List Record) (fields : List ByteFields)
    (file : String) (imports : List Vive.Std.Library) (raw : RawProc) : Result Proc := do
  let loc := raw.header.location
  if let some spec := raw.byteMap then return spec.declaration raw.name file loc raw.isPrivate
  if let some width := raw.tableWidth then return ← WordTable.procedure raw.name file loc raw.isPrivate width raw.body
  let signature ← rawSignature raw
  let p := decorate raw (← problemAt loc (Header.read resolve imports loc file raw.name raw.isPrivate signature))
  if raw.isMethod then return {p with isMethod := true, interfaceMember := signature.member}
  if let some leaf := raw.nativeLeaf then
    let callback ← raw.callback.mapM fun spec => problemAt loc do
      let (name,args) ← nameArg spec
      return (name,← args.mapM (resolve p.params))
    let effect ← raw.effect.mapM fun (instant,spec) => problemAt loc (providerEffect p instant spec)
    return {p with nativeLeaf := some leaf, foreignMode := raw.foreignMode, callback, providerEffect := effect}
  Body.read resolve records fields loc p raw.body

/-- Byte layouts describe source spelling. Checked operations and host signatures remain in the program. -/
structure SourceDeclarations where
  program : Program
  byteLayouts : List ByteFields

def parseInputs (modules : List Vive.Source.Module) : Result (List Inputs) := do
  let codes := modules.flatMap fun m => m.declarations.toList.filterMap fun d =>
    if d.header.words.head? == some "codes" then some d.header.words else none
  distinct "code family" (codes.filterMap (·[1]?))
  distinct "code macro" (codes.filterMap (·[3]?))
  modules.mapM parseModule

structure Vocabulary where
  types : TypeScope
  records : List Record
  sets : List LayoutSet
  fields : List ByteFields

def vocabulary (files : List Inputs) : Result Vocabulary := do
  let aliases ← (files.flatMap (·.aliases.toList)).mapM fun ln =>
    problemAt ln.location (parseAlias ln.location ln.words)
  let rawRecords ← files.flatMapM fun f => f.records.toList.mapM fun ln =>
    problemAt ln.location (RecordSource.header f.path ln)
  let arities := rawRecords.map fun r => (r.name, r.params.length)
  let hosts := (rawRecords.filter (·.isHostView)).map (·.name)
  let types ← TypeScope.prepare aliases arities hosts
  let resolve := types.resolve
  let mut declared : Std.HashSet String := {}
  let mut parsedRecords := #[]
  for r in rawRecords do
    let (present, next) := declared.containsThenInsert r.name
    if present then throw s!"{r.location}: duplicate record '{r.name}'"
    declared := next
    parsedRecords := parsedRecords.push (← problemAt r.location (RecordSource.declaration resolve r))
  let records := parsedRecords.toList
  let sets ← (files.flatMap (·.layouts.toList)).mapM fun ln =>
    problemAt ln.location (LayoutSet.parse ln.words)
  distinct "layout set" (sets.map (·.name))
  let mut reverseFields : List ByteFields := []
  for ln in files.flatMap (·.byteFields.toList) do
    let layout ← problemAt ln.location (ByteFields.parse ln.words)
    if reverseFields.any (·.name == layout.name) then
      throw s!"{ln.location}: duplicate byte layout '{layout.name}'"
    reverseFields := layout :: reverseFields
  let fields := reverseFields.reverse
  return {types,records,sets,fields}

def Vocabulary.expand (v : Vocabulary) (d : RawProc) : Result (List RawProc) :=
  match d.mapArgs with
  | some args => problemAt d.header.location (RawProc.expandMap v.sets d.header d.isPrivate args)
  | none => .ok [d]

def Vocabulary.procedures (v : Vocabulary) (f : Inputs) : Result (List Proc) := do
  let raw ← f.procs.toList.flatMapM v.expand
  raw.mapM (procedure v.types.resolve v.records v.fields f.path f.imports)

def readBindings (resolve : Resolve) (files : List Inputs) : Result (List MethodBinding) :=
  files.flatMapM fun f => f.bindings.toList.mapM fun line => problemAt line.location do
    let ["bind", spec, target] := line.words | throw "expected 'bind method<T,...> implementation'"
    let (method, args) ← nameArg spec
    let (concrete, openArity) ← if args.contains "_" then do
      let receiver :: rest := args | throw "a receiver binding needs a nominal policy"
      unless receiver != "_" && !rest.isEmpty && rest.all (· == "_") do
        throw "a receiver binding needs a concrete policy followed by open type arguments"
      pure ([receiver], rest.length)
    else pure (args, 0)
    let (target,params) ← declaredName target
    return { method, types := ← concrete.mapM (resolve params), openArity, target, params,
             origin := f.path, location := line.location : MethodBinding }

def parseLinked (modules : List Vive.Source.Module) : Result SourceDeclarations := do
  let files ← parseInputs modules
  let scope ← vocabulary files
  let procs ← files.flatMapM scope.procedures
  ProcedureScope.checkNames procs
  let bindings ← readBindings scope.types.resolve files
  return ⟨{records := scope.records,procs,bindings},scope.fields⟩

def declarations (modules : List Vive.Source.Module) : Result SourceDeclarations :=
  Frontend.Layouts.resolve modules >>= parseLinked

/-- Providers publish their resolved source vocabulary and frame headers. Their
    procedure bodies and method bindings have already passed Core admission. -/
def packageDeclarations (modules imports : List Vive.Source.Module) :
    Result (SourceDeclarations × List Vive.Source.Module) := do
  let all ← Frontend.Layouts.resolve (modules ++ imports)
  let own := all.take modules.length
  let vocabulary := fun (d : Vive.Source.Declaration) =>
    ["codes","frame","host","record","resource","mobile","variant","sealed","opaque","type","layouts","bytefields","import"].contains (d.words.headD "")
  let imported := (all.drop modules.length).map fun m =>
    {m with declarations := m.declarations.filter vocabulary}
  let header := fun (d : Vive.Source.Declaration) => do
    if vocabulary d then return some d
    let some p ← d.procedure? | return none
    return some {d with procedure := some p, body := #[], missingCalls? := none}
  let headers ← own.mapM fun m => do return {m with declarations := ← m.declarations.filterMapM header}
  return (← parseLinked (own ++ imported), headers)

/-- Elaborate a linked source set with its module identities and import edges. -/
def fromFiles (input : Vive.Source.Files) : Result SourceDeclarations :=
  input.modules >>= declarations

end Vive.Frontend
