-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Reachable
import Vive.Source.Procedure
import Vive.Frontend.Body
import Vive.Frontend.Bindings
import Vive.Frontend.Inputs
import Vive.Frontend.Layouts
import Vive.Frontend.Nominal
import Vive.Frontend.Provider
import Vive.Core.Aliases
import Vive.Core.ByteFields
import Vive.Core.ByteMap
import Vive.Core.DeferredIndex
import Vive.Core.Foreign.Parameters
import Vive.Core.IR.StoredTypes
import Vive.Core.LiteralTable
import Vive.Core.SourceScope
import Vive.Core.Syntax.RawProc

/-! Resolve a linked Core program. Each procedure has one signature, one lexical
    scope and one body, including its data operations and library grants. -/
namespace Vive.Frontend

open Vive.Core

open Vive.Core.Syntax (RawProc)

open Header (Resolve)

/-- A region provider's unmarked nominal owner is an edit. Resolve the
    type in the provider's module and preserve any explicit mode. -/
def providerFrame (resolve : Resolve) (leaf : NativeLeaf) (frame : Vive.Source.Signature) : Vive.Source.Signature :=
  match leaf, frame.logical with
  | .region .., none => Id.run do
    let (pre,slots) := frame.entry.span fun f => !(f matches .slot _)
    let .slot owner :: rest := slots | return frame
    if owner.mode != .place then return frame
    let some spelling := owner.type <|> frame.resultType owner.name | return frame
    unless resolve [] spelling matches .ok (.named ..) do return frame
    let entry := pre ++ .slot {owner with mode := .edit} :: rest
    return {frame with entry, logical := some {}}
  | _, _ => frame

def decorate (raw : RawProc) (p : Proc) : Proc :=
  let kind := if raw.worker matches .method _ then "method" else "proc"
  let cold := match raw.worker with | .code p => p.cold | _ => false
  let modifiers := raw.header.words.drop (raw.header.words.idxOf kind + 2)
  let deadlockFree := (modifiers.dropWhile (· == "cold")).head? == some "deadlock_free"
  {p with
    callbackIssuer? := raw.header.issuers[1]?.join,
    deadlockFree, issuedIn := raw.header.issuedIn, peer? := raw.peer?.map (Source.peerPath p.origin),
    sourceName := raw.sourceName?.getD p.name, sourceSlots := raw.sourceSlots
    cold, policyDefault := raw.header.words.head? == some "policy" && !p.params.isEmpty}

def procedure (resolve : Resolve) (records : List Record) (fields : List ByteFields)
    (file : String) (imports : List Vive.Std.Library) (raw : RawProc) : Result Proc := do
  let loc := raw.header.location
  let read (signature : Vive.Source.Signature) (infer : Bool) : Result Proc := do
    let p := decorate raw (← problemAt loc (Header.read resolve imports loc file raw.name raw.isPrivate signature))
    -- The open method and its indirect provider carry the same receiver contract.
    let args := if infer || signature.openReceiver?.isSome then Header.resultOrigins signature p.args else p.args
    return {p with args}
  match raw.worker with
  | .map spec =>
    let spec := {spec with issuer? := raw.header.issuers[1]?.join}
    return {(spec.declaration raw.name file loc raw.isPrivate) with sourceName := raw.sourceName?.getD raw.name}
  | .table width =>
    WordTable.procedure raw.name file loc raw.isPrivate width raw.body (raw.sourceName?.getD raw.name)
  | .code decl =>
    Body.read resolve records fields loc (← read decl.frame true) raw.body
  | .method sig =>
    let p ← read sig false
    return {p with isMethod := true, interfaceMember := sig.member}
  | .foreign b =>
    let leaf := b.target
    let p ← read (providerFrame resolve leaf b.procedure.frame) false
    let callback ← b.callback.mapM fun spec => problemAt loc (Provider.callback resolve p spec)
    let callbackPrefix := (b.callback.map (·.2.length)).getD 0
    let effect ← b.effect.mapM fun (instant,spec) => problemAt loc (Provider.read p instant spec)
    let cCall? ← b.abi.mapM fun spec => problemAt loc (Provider.cCall spec)
    let firstOwnerEdit? := Foreign.firstOwnerEdit? records leaf p.args
    return {p with nativeLeaf := some leaf, firstOwnerEdit?, foreignMode := b.mode, callback, callbackPrefix, providerEffect := effect, cCall?}

/-- Byte layouts describe source spelling. Checked operations and host signatures remain in the program. -/
structure SourceDeclarations where
  program : Program
  byteLayouts : List ByteFields

/-- Check linked identities, including headers retained by compiled dependencies. -/
private def distinctFamilies (groups : List Source.CodeFamily) : Result Unit := do
  if let some key := duplicate? (groups.map (·.name)) then
    for group in groups.reverse do
      if group.name == key then group.declaration.header.problem group.conflict

def parseInputs (modules : List Vive.Source.Module) : Result (List Inputs) := do
  let codes := modules.flatMap fun m => m.declarations.toList.filterMap Source.Declaration.codeFamily?
  distinctFamilies codes
  Identifier.distinct "code macro" (codes.filterMap (·.macro?))
  modules.mapM parseModule

structure Vocabulary where
  types : TypeScope
  records : List Record
  fields : List ByteFields
  peers : Std.HashSet (String × String) := {}

/-- A grant only applies where the owner is in the peer's import scope. Linking
    recomputes the relation from the current sources and retained headers. -/
private def callablePeers (files : List Inputs) : Result (Std.HashSet (String × String)) := do
  let mut requests : Std.HashMap String (List (String × String)) := {}
  for f in files do
    for raw in f.procs do
      if let some peer := raw.peer? then
        unless Source.peerFilename peer && raw.header.issuedIn == some f.path && raw.isPrivate do
          throw s!"{raw.header.location}: only the declaring source of a private procedure can name a sibling"
        let target := Source.peerPath f.path peer
        requests := requests.insert target ((f.path,peer) :: requests.getD target [])
  if requests.isEmpty then return {}
  let deps := Analysis.toMap files fun f => (f.path,f.dependencies)
  return requests.fold (fun peers target batch =>
    -- An absent sibling cannot call the helper. Preserve its declared grant
    -- so packages selecting different roots publish the same owner.
    if !deps.contains target then batch.foldl (·.insert ·) peers
    else
      let visible := Source.importsFor deps target
      batch.foldl (fun peers request => if visible.contains request.1 then peers.insert request else peers) peers) {}

def Vocabulary.scoped (v : Vocabulary) (file : String) (raw : RawProc) : RawProc :=
  {raw with peer? := raw.peer?.filter fun peer => v.peers.contains (file,peer)}

private def checkSelectedFields (rawRecords : List RecordSource) (records : List Record) : Result Unit := do
  let selects := fun raw : RecordSource => raw.fields.contains "("
  if rawRecords.any selects then
    let products := RecordSource.indexProducts records
    for raw in rawRecords, parent in records do
      if selects raw then problemAt raw.location (raw.checkSelectors parent products)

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
    declared := next
    if present then throw s!"{r.location}: duplicate record '{r.name}'"
    parsedRecords := parsedRecords.push (← problemAt r.location (RecordSource.declaration resolve r))
  let records := parsedRecords.toList
  checkSelectedFields rawRecords records
  let rows := files.flatMap (·.byteFields.toList)
  let fields ← ByteFields.collect rows
  for layout in fields, row in rows do
    if declared.contains layout.name || (types.alias? layout.name).isSome then
      throw s!"{row.location}: byte layout '{layout.name}' shares its name with a type"
  let peers ← callablePeers files
  return {types,records,fields,peers}

def Vocabulary.byteFields (v : Vocabulary) (f : Inputs) :=
  f.byteNames?.elim v.fields (ByteFields.visible v.fields)

/-- Applied input types recur on exits, in locals and across generated
    procedures. A resolved type can be reused with the same parameter names. -/
def Vocabulary.fileTypes (v : Vocabulary) (f : Inputs) :
    {r : Resolve // r = v.types.resolve} :=
  let Reading := fun params s => {r : Result Ty // r = v.types.resolve params s}
  let parsed : Std.DHashMap String (fun s => Σ params, Reading params s) := Id.run do
    let mut cache := {}
    for d in f.procs do
      let fields := match d.worker with
        | .code p => p.frame.entry
        | .method sig => sig.entry
        | .foreign b => b.procedure.frame.entry
        | _ => []
      for field in fields do
        let .slot slot := field | continue
        let some ty := slot.type | continue
        if ty.back == '>' && !cache.contains ty then
          let .ok decl := declaredProc d.name | continue
          cache := cache.insert ty ⟨decl.params,v.types.resolve decl.params ty,rfl⟩
    return cache
  let read (params : List String) (s : String) : Reading params s := Id.run do
    if let some hit := parsed.get? s then
      if same : hit.1 = params then return same ▸ hit.2
    return ⟨v.types.resolve params s,rfl⟩
  if parsed.isEmpty then ⟨v.types.resolve,rfl⟩
  else ⟨fun params s => (read params s).val, by funext params s; exact (read params s).property⟩

def Vocabulary.procedures (v : Vocabulary) (f : Inputs) : Result (List Proc) :=
  let fields := v.byteFields f
  let resolve := (v.fileTypes f).val
  f.procs.toList.mapM fun d => procedure resolve v.records fields f.path f.imports (v.scoped f.path d)

/-- Check a default against the resolved type, including aliases, before
    publishing a source header. The checked record carries only its layout. -/
def checkFieldDefaults (modules : List Vive.Source.Module) (records : List Record) : Result Unit := do
  let byName := deferredIndex fun _ => Record.byName records
  for m in modules do
    for d in m.declarations do
      let some defaults := d.fieldDefaults? | continue
      let (_,_, _ :: name :: _) := Vive.Source.recordModifiers d.words
        | d.header.problem "expected a product with defaults"
      let some record := byName.get[name.takeWhile (· != '<')]?
        | d.header.problem s!"unknown record '{name}'"
      let fields := Analysis.toMap record.fields fun f => (f.name,f.ty)
      if let some (k,n) := defaults.find? (fun (k,n) => !Header.integerDefaultFits fields[k]? n) then
        d.header.problem s!"default {n} for '{k}' requires an integer field in range"

def parseLinked (modules : List Vive.Source.Module) : Result SourceDeclarations := do
  let files ← parseInputs modules
  let scope ← vocabulary files
  checkFieldDefaults modules scope.records
  let procs ← files.flatMapM scope.procedures
  ProcedureScope.checkNames procs
  let bindings ← readBindings scope.types.resolve files
  return ⟨{records := scope.records,procs,bindings},scope.fields⟩

def declarations (modules : List Vive.Source.Module) : Result SourceDeclarations :=
  Frontend.Layouts.resolve modules >>= parseLinked

/-- Declarations that travel with a package and participate in name
    resolution in each importer. Procedure bodies and file imports stay with the provider. -/
def Vocabulary.retains (d : Vive.Source.Declaration) : Bool :=
  let tag := d.words.headD ""
  if tag == "static" then d.words[1]? == some "table"
  else ["codes","frame","host","record","resource","mobile","variant","sealed","opaque","type","domain","layouts","bytefields"].contains tag

/-- Providers publish their resolved source vocabulary and frame headers. Their
    procedure bodies and method bindings have already passed Core admission. -/
def packageDeclarations (modules imports : List Vive.Source.Module) :
    Result (SourceDeclarations × List Vive.Source.Module) := do
  -- A client supplies each named group once. Preserve its declared states
  -- and infer the types of ordinary slots from the fully expanded program.
  let (all,declared?) ← Layouts.withLayouts (modules ++ imports) fun framed expanded =>
    let annotate := Layouts.annotations expanded
    (annotate expanded, if framed then some (annotate modules) else none)
  let own := all.take modules.length
  let imported := (all.drop modules.length).map fun m =>
    {m with declarations := m.declarations.filter Vocabulary.retains}
  let source ← parseLinked (own ++ imported)
  -- Keep the exact public lookup data when a provider omits its executable bodies.
  let indexed := Core.deferredIndex fun _ => Std.HashMap.ofList <| source.program.procs.filterMap fun p => do
    let table ← p.body[0]?.bind (·.literalTable)
    return (p.name,table.words)
  let header := fun (d : Vive.Source.Declaration) => do
    if Vocabulary.retains d then return some d
    if let ["table",name,_] := d.words then
      let words := if d.isPrivate then "private" :: d.tableHeader else d.tableHeader
      let tableType? := if d.isCodeColumn then d.tableType? else none
      let body := if d.isPrivate || d.isCodeColumn then #[] else
        #[{d.header with content := .text (indexed.get[name]!.toList.map toString)}]
      return some {header := {d.header with content := .text words},tableType?,body,
                   sourceName? := d.sourceName?}
    let some p ← d.procedure? | return none
    let call := {d with
      procedure := some p, body := #[], scopedPlaces? := none, labelDuties? := none
      missingCalls? := none}
    return some call.publicLabels
  let headers ← (declared?.getD own).mapM fun m => do return {m with declarations := ← m.declarations.filterMapM header}
  return (source, headers)

end Vive.Frontend
