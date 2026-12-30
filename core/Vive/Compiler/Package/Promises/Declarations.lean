-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Methods
import Vive.Compiler.Package.Promises
import Vive.Compiler.Package.Sources
import Vive.Surface.Driver.TemplateFacts
import Vive.Core.Declarations.Checked
import Vive.Core.Declarations.Json
import Vive.Core.Declarations.Names
import Vive.Core.DeferredIndex
import Vive.Compiler.FrameFacts
import Vive.Compiler.ProviderAuthorities

namespace Vive.Compiler.Package.Promises
open Core Lean

private def label : String → String := Surface.Driver.SelectionNames.spell {}

/-- The record a caller can construct or inspect, including source defaults. -/
def nominalShape (records : List Record) (r : Record) (h : Option Source.Declaration)
    (spell : String → String := id) : Json :=
  let n := Declarations.nominal records none r
  let selections := h.toList.flatMap fun d => (Source.RecordMembers.selections d.words).2
  let visible := n.constructible || r.openCases
  let defaults := if n.constructible then h.bind (·.fieldDefaults?) else none
  let order := if visible then (r.fields.filter (·.isOrderField)).map (·.name) else []
  let payloads := if visible && !r.cases.isEmpty then r.fields.map (·.name) else []
  let shown := {n with name := spell n.name, disposer := none}
  (toJson (Declarations.nominalJsonAs spell shown)).mergeObj <| Json.mkObj <|
    Json.opt "permissions" (if n.constructible then none else some (nominalPermissions records r)) ++
    Json.opt "fieldDefaults" defaults ++ Json.opt "emptyValue" (publicEmptyValue? r) ++
    [("order",toJson order),("payloads",toJson payloads),
     ("selections",toJson selections),("vtable",toJson r.vtable)]

private def nominalIndex (records : List Record) (frames : List Source.Declaration) :=
  let headers := Std.HashMap.ofList (frames.filterMap fun d =>
    if d.procedure.isSome then none else (Surface.Frame.TypeNames.declared? d).map (·,d))
  let effects := DropEffects.headers records
  Analysis.toMap records fun r =>
    (r.name,Thunk.mk fun _ => disposalFacts effects r (nominalShape records r headers[r.name]? label))

/-- Pass the lazy indexes into the lookup so each captured name shares the same scope. -/
private def lookupShape (index : Thunk (Std.HashMap String (Thunk Json))) (scope : Thunk TypeScope)
    (name : String) : Option Json :=
  (index.get[name]?).map (·.get) <|> (scope.get.alias? name).map fun (params,ty) =>
    Json.mkObj [("name",.str (label name)),("params",toJson params),
      ("resolved",toJson (Declarations.typeJsonAs label ty))]

/-- Only layouts reachable from the selected declaration affect its promises. -/
private def referencedTypes (scope : Thunk TypeScope) (edges : Thunk Source.Reachable.Imports)
    (shape : String → Option Json) (roots : List String) (own : Option String) : List (String × Json) :=
  if roots.isEmpty then [] else
  let used := Declarations.typeClosure edges.get scope.get roots
  let facts := (own.elim used used.erase).toList.filterMap fun name => (shape name).map (label name,·)
  if facts.isEmpty then [] else [("referencedTypes",Json.mkObj facts)]

private def includeTypes (frames : FrameNames) (refs : List String → Option String → List (String × Json)) :
    Json → List String → Json := fun row types =>
  let roots := Surface.Driver.typeRoots types
  let (layouts,slots) := frames.section [] roots false label label fun f => some f.origin
  let frames := layouts.map fun (_,v) => ("referencedFrames",v)
  row.mergeObj (Json.mkObj (frames ++ refs (roots ++ Surface.Driver.typeRoots slots) none))

/-- Equal source names in distinct files can carry separate obligations. -/
def reference (d : Proc) :=
  d.linkageOrigin.getD d.origin ++ "::" ++ d.sourceName

/-- Keep dispatch keys in the same order for source review and authored promises. -/
def methodBindings (target : String → Json) (b : ProcedureBindings) : Json :=
  Json.mkObj [
    ("default",toJson b.hasDefault),
    ("targets",unique (b.targets.map fun (ts,n) => toJson (ts,target n))),
    ("receivers",unique (b.receivers.map fun (t,n) => toJson (t,target n))),
    ("families",unique (b.families.map fun (n,f) => toJson (n,f.params,f.associated,target f.target)))]

/-- A frame, code family or table keeps its owner at a reexport. Only
    selected labels need the checked header or its reachable slot types. -/
private def dataRows (identity : String) (modules : List Surface.Package.Interface) (storage : FrameNames)
    (exports : List Surface.Package.ExportedName) (frames : List Source.Declaration)
    (refs : List String → Option String → List (String × Json)) : DeclarationRows := fun wanted => do
  let labels := fun (es : List Surface.Package.ExportedName) =>
    Analysis.groupRows es fun e => (e.symbol,e.name)
  let tables := labels (Surface.Package.exportedNames identity modules (·.exports.tables))
  let codes := labels (Surface.Package.exportedNames identity modules (·.exports.codes))
  if exports.isEmpty && tables.isEmpty && codes.isEmpty then return []
  let layouts := Core.deferredIndex fun _ => labels exports
  let indexed := Core.deferredIndex fun _ => Std.HashMap.ofList <| frames.filterMap fun d => do
    let "table" :: key :: _ := d.words | none
    return (key,← d.body[0]?)
  let cells (name ty : String) (row? : Option Source.Line) : Result Json := do
    let some row := row? | throw s!"missing public cells for table '{name}'. Repack its provider."
    return indexedCells ty row.words.toArray
  let mut rows := []
  for d in frames do
    let (names,field,row) ← match d.words with
      | "frame" :: key :: _ => do
        let some names := layouts.get[key]? | continue
        let f := storage.layouts[key]!
        let roots := Surface.Driver.typeRoots (f.fields.filterMap (·.type))
        pure (names,"type",(frameLayout f label (some f.origin)).mergeObj (Json.mkObj (refs roots none)))
      | "codes" :: key :: _ => do
        let names := (codes.getD key []).filter wanted
        if names.isEmpty then continue
        let row ← codeFamily (label key) d
        pure (names,"codes",row)
      | ["static","table",key] => do
        let names := (tables.getD key []).filter wanted
        if names.isEmpty then continue
        pure (names,"table",staticTableShape d (label key))
      | "table" :: key :: _ => do
        if d.isCodeColumn then continue
        let names := (tables.getD key [] ++ Source.LabelIndex.columnNames tables key).filter wanted
        if names.isEmpty then continue
        let _ :: _ :: ty :: rest := d.tableHeader | continue
        let name := label key
        let row := (← cells name ty d.body[0]?).setObjVal! "name" (.str name)
        if let ["offsets",index,width] := rest then
          let companion := label index
          let bounds := (← cells companion width indexed.get[index]?).setObjVal! "table" (.str companion)
          pure (names,"table",row.setObjVal! "offsets" bounds)
        else pure (names,"table",row)
      | _ => continue
    for name in names do rows := (name,field,row) :: rows
  return rows

def hasProviders (records : List Record) (members : List Member) :=
  members.any (·.signature.nativeLeaf.isSome) || records.any StorageProvider.host

/-- The principal worker dispatches bindings for an authored slice procedure. -/
def principalWorkers (units : List Unit) : List (String × String) :=
  (units.flatMap (·.slices)).filterMap fun s =>
    (s.entries.lookup "").map fun n => (s.source.name,n)

private def bindingRoots (b : ProcedureBindings) :=
  Declarations.typeReferences <| b.targets.flatMap Prod.fst ++ b.receivers.map Prod.fst ++
    b.families.flatMap (fun (n,f) => Ty.named n [] :: f.associated)

private def unnamedTypes (frames : List Source.Declaration) :=
  Core.deferredIndex fun _ => Std.HashSet.ofList <| frames.filterMap fun d =>
    if d.procedure.isNone && d.sourceName?.isNone && d.header.words.head? == some "private"
    then Surface.Frame.TypeNames.declared? d else none

/-- Lifted closures implement the interface for a receiver no caller can name. -/
private def namedBindings (unnamed : Thunk (Std.HashSet String)) (b : ProcedureBindings) :=
  let named : Ty → Bool
    | .named n _ => !unnamed.get.contains n
    | _ => true
  {b with
    targets := b.targets.filter fun (ts,_) => ts.head?.all named
    receivers := b.receivers.filter fun (t,_) => named t
    families := b.families.filter fun (n,_) => !unnamed.get.contains n}

/-- Capture selector names in the graph that publishes their bindings. Only
    imported policies can gain registrations outside their declaring package. -/
def issuedSelectors (modules : List Source.FileExports) (own : Unit) (deps : List Unit) :=
  let units := own :: deps
  let visible := Core.deferredIndex fun _ => Surface.Driver.SelectionNames.publicWorkers modules
  let sources := Core.deferredIndex fun _ => Std.HashMap.ofList ((principalWorkers units).map Prod.swap)
  let offered := fun n => visible.get.contains (sources.get.getD n n)
  let imported := Std.HashSet.ofList <| deps.flatMap fun u => u.members.filterMap fun m =>
    let d := m.signature
    if (d.isMethod || d.policyDefault) && offered d.name then some d.name else none
  let unnamed := Core.deferredIndex fun _ =>
    (unnamedTypes (units.flatMap fun u => u.headers.flatMap (·.declarations.toList))).get
  let select := fun (public_ : String → Bool) (u : Unit) => u.methods.flatMap fun (n,b) =>
    if public_ n then bindingRoots (namedBindings unnamed b) else []
  let roots := select offered own ++ if imported.isEmpty then [] else deps.flatMap (select imported.contains)
  (if roots.isEmpty then none else some (Std.HashSet.ofList roots).toList, imported.toList.map ("bindings/" ++ ·))

def providers (units : List Unit) (records : List Record) (members : List Member)
    (exposed : List Source.FileExports) (methods : MethodTable) (slots : SlotTypes)
    (headerTypes : Thunk (Result (List String))) (closure : List String → Source.Reachable.Paths) :
    Result (Thunk ProviderContract.Report) := do
  unless hasProviders records members do return .pure ⟨fun _ => .arr #[],fun _ => []⟩
  let types ← headerTypes.get
  let lookup := Core.deferredIndex fun _ =>
    let sites := members.map fun m => ProviderContract.Site.mk m.signature m.calls m.storage m.callTypes? m.methodSites? m.storageTypes?
    let workers := Thunk.mk fun _ => sites.map (·.worker)
    let adapters := principalWorkers units
    let sources := Std.HashMap.ofList (adapters.map Prod.swap)
    let (spell,roles) := Surface.Driver.SelectionNames.authorityNames {} exposed workers sources
      (fun public_ roots => closure (operands slots public_ ++ types ++ roots))
    ProviderContract.authorities records sites adapters methods id spell roles
  return lookup

/-- Generic calls can select a fixed authority even while other operands remain open. -/
def grants (hosts : Thunk ProviderContract.Report) (m : Member) : List String :=
  if m.signature.params.isEmpty then m.abi.grants else hosts.get.trust m.signature.name

/-- Admission and inspection use the same retained definitions, even at a reexport. -/
def published (identity : String) (modules : List Surface.Package.Interface) (units : List Unit)
    (templates : Surface.Package.Templates) (bindings : Surface.Package.TemplateBindings)
    (pinned? : Option Json := none) :
    Result (List Published × DeclarationRows) := do
  -- Admission compares repeated interfaces and keeps the first supplier.
  -- Read its data once, including the companion columns of a row table.
  let frames := Id.run do
    let mut seen := ({} : Std.HashSet (Option String))
    let mut rows := #[]
    for u in units do
      for file in u.headers do
        if seen.contains file.file then continue
        seen := seen.insert file.file
        rows := rows ++ file.declarations
    return rows.toList
  let calls := (frames.foldl Surface.Frame.Callables.withType {}).bindAliases
  let records := units.flatMap (·.records)
  let shapes := Thunk.mk fun _ => frames.foldl Surface.Frame.RecordShapes.declare {}
  let written := Core.deferredIndex fun _ =>
    writtenTypes (records.map (Declarations.nominal records none)) calls shapes
      (Core.deferredIndex fun _ => modules.map (·.exports)) label
  let slots := if calls.aliasScope.isNone then {} else slotIndex written.get frames label
  let members := units.flatMap (·.members)
  let policies ← mergeMethods units
  let (workers,find) := publish identity modules members frames (units.flatMap (·.slices)) slots policies
  return (workers,fun wanted => do
    let forms := Surface.Package.exportedNames identity modules (·.exports.templates)
    let selected := forms.filterMap fun e => do
      let group? := e.localName.dropPrefix? (Surface.Frame.Logical.publicKey "")
      let name := {e with localName := group?.elim e.localName (·.toString)}.name
      guard (wanted name)
      return (e.symbol,name,if group?.isSome then "signature" else "template")
    let scope := Thunk.mk fun _ => calls.typeScope
    let index := Thunk.mk fun _ => nominalIndex records frames
    let shape := fun key => do
      if let some info := lookupShape index scope key then
        let row := written.get.addTo key info
        return (calls.packets[key]?).elim row fun fields => row.setObjVal! "packet" (packetFields fields)
      let d ← calls.byteLayouts[key]?
      let layout ← d.get.toOption
      let layout := {layout with name := label key}
      return Declarations.asJson Surface.Driver.integerJson (JsonOutput.encode layout)
    let edges := Thunk.mk fun _ => written.get.edges
    let refs := referencedTypes scope edges shape
    let exports := Surface.Package.exportedNames identity modules (·.nominals)
    let named := Std.HashSet.ofList (exports.map (·.symbol))
    let saved := fun (j : Option Json) key => j.bind fun x => (x.getObjVal? key).toOption
    let mut storage : FrameNames := {}
    for file in units.flatMap (·.headers) do
      for d in file.declarations do
        if d.words.head? != some "frame" then continue
        for f in (← Frontend.Layouts.schema (file.file.getD "") {} d).rev do
          storage := {storage with layouts := storage.layouts.insert f.key f}
    let close := includeTypes storage refs
    let sources := Std.HashMap.ofList ((principalWorkers units).map Prod.swap)
    let authored := fun n => sources.getD n n
    let unnamed := unnamedTypes frames
    let methods := Analysis.toMap policies fun (n,row) => (authored n,namedBindings unnamed row)
    -- Open implementations can constrain their arguments. Preserve the
    -- positions without publishing a private worker's parameter names.
    let bounds := Core.deferredIndex fun _ => Std.HashMap.ofList <| members.filterMap fun m => do
      let d := m.signature
      guard (!d.bounds.isEmpty)
      return (d.name,unique (d.bounds.map fun (k,n) => toJson (d.params.idxOf n,k)))
    let target := fun n =>
      let owner? := (find n (authored n)).map fun w => reference w.worker.signature
      Json.mkObj (Json.opt "definition" owner? ++ Json.opt "bounds" bounds.get[n]?)
    let choices := fun (d : Proc) => Id.run do
      -- A caller can also pin a generic before its first exact override.
      let default? : Option ProcedureBindings := if d.params.isEmpty then none else some {hasDefault := true}
      let some b := methods[d.name]? <|> default? | return none
      return some ((methodBindings target b).mergeObj (Json.mkObj (refs (bindingRoots b) none)))
    let scopes := Core.deferredIndex fun _ => Std.HashMap.ofList bindings
    let exposed := modules.map (·.exports)
    let headerTypes := Thunk.mk fun _ =>
      Surface.Driver.publicFrameRoots storage exposed templates fun file => (scopes.get.getD file {}).nominals
    let hosts ← providers units records members exposed policies slots headerTypes
      (fun names => Declarations.typeClosure edges.get scope.get (names ++ units.flatMap (·.selectorTypes?.getD [])))
    let params := fun (w : Published) (claim? : Option Json) =>
      -- A newly public name must not drop an earlier pin of its unnamed layout.
      let prior := saved claim? "referencedTypes"
      let roots := (Declarations.typeReferences (w.worker.signature.args.map (·.ty))).filter fun n =>
        !named.contains n || prior.any fun s => (s.getObjVal? (label n)).isOk
      let args := (slots.getD w.worker.signature.name []).flatMap (·.2.names)
      let asked := fun key => pinned?.isNone || (saved claim? key).isSome
      let bindings? := if asked "bindings" then choices w.worker.signature else none
      let hosts? := if asked "providers" then some (hosts.get.rows w.worker.signature.name) else none
      let trust? := if asked "trust" && !w.worker.signature.params.isEmpty then
        some (grants hosts w.worker) else none
      ("definition",toJson (reference w.worker.signature)) ::
        Json.opt "providers" hosts? ++ Json.opt "trust" trust? ++ Json.opt "bindings" bindings? ++ refs (args ++ roots) none
    let inputs := workers.flatMap fun w =>
      if !wanted w.name then [] else
        (params w (saved pinned? w.name)).map fun (k,v) => (w.name,k,v)
    let visible := exports.filter fun e => wanted e.name
    let types := visible.flatMap fun e =>
      let row := (shape e.symbol).toList.map fun self =>
        (e.name,"type",self.mergeObj (Json.mkObj (refs [e.symbol] (some e.symbol))))
      let offered := e.source.exports.inherent.getD e.symbol {}
      let claims := saved (saved pinned? e.name) "methods"
      if claims.isNone && (pinned?.isSome || offered.isEmpty) then row else
      let methods := offered.toList.filterMap fun (label,key) => do
        let claim? := saved claims label
        guard (claims.isNone || claim?.isSome)
        let w ← find label key
        let facts := offer w.worker w.shape
        return (label,facts.mergeObj (Json.mkObj (params w claim?)))
      (e.name,"methods",Json.mkObj methods) :: row
    let headers ← dataRows identity modules storage visible frames refs wanted
    let types := inputs ++ headers ++ types
    if selected.isEmpty then return types
    let definitions := Std.HashMap.ofList (← readTemplates templates)
    let mut reports := types
    for (key,name,kind) in selected do
      let some f := definitions[key]? | continue
      let scope := scopes.get.getD f.file {}
      let labels : Surface.Driver.SignatureNames :=
        {owner? := (_root_.System.FilePath.mk f.file).fileStem, visible := scope.nominals}
      let (row,roots) ← Surface.Driver.definitionFact f key labels
      reports := (name,kind,close row roots) :: reports
    return reports)

end Vive.Compiler.Package.Promises
