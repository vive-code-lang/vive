-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.FileSignature
import Vive.Surface.Provider.Inquiry
import Vive.Surface.Package.Signature
import Vive.Compiler.Package.Load
import Vive.Core.CLayout.Types
import Duties
import Embedded
import Imports
import Spawn

/-! Built against draft 491, outside the current compiler. Read the same captured
    source closure that resolved the old caller, including generated row origins. -/
open Lean Vive

namespace Migration

private def importInfo (dep : Source.FileImport × String) : Json :=
  let (d,path) := dep
  let kind := match d.kind with | .plain => "plain" | .publish => "publish" | .provider => "provider"
  Json.mkObj [("line",toJson d.line), ("name",toJson d.name), ("alias",toJson d.alias),
              ("kind",toJson kind), ("path",toJson path)]

private def argumentOrigins (files : Source.Files) : Json × Json × Json := Id.run do
  let mut sites := #[]
  let mut invocations := #[]
  let mut callers := #[]
  for (file,frame) in files.preparedFrames.toList do
    let some e := frame.expansion | continue
    for row in e.sites, line in [1:e.sites.size+1] do
      if !row.invocations.isEmpty then
        invocations := invocations.push (toJson ((file,line),row.invocations))
      if !row.staticCallers.isEmpty then
        callers := callers.push (toJson ((file,line),row.staticCallers))
      for (offset,src) in row.argumentSites do
        sites := sites.push (toJson ((file,line,offset+1),src))
  return (.arr sites,.arr invocations,.arr callers)

private def slot (s : Core.Slot) : Json :=
  Json.mkObj [("name",toJson s.name), ("type",toJson s.ty.spelling), ("live",toJson s.live),
              ("roots",toJson s.roots), ("at",toJson s.location)]

private def proc (p : Core.Proc) : Json :=
  let body := p.body.map fun ln =>
    Json.mkObj [("location",toJson ln.location), ("words",toJson ln.words),
                ("targets",toJson (Source.Targets.ofInstruction ln.content))]
  Json.mkObj [("name",toJson p.name), ("sourceName",toJson p.sourceName),
    ("location",toJson p.location), ("origin",toJson p.origin), ("private",toJson p.isPrivate),
    ("grants",toJson (p.args.filterMap (·.brand))),
    ("args",toJson (p.args.map slot)), ("locals",toJson (p.locals.map slot)),
    ("ok",toJson p.yes), ("err",toJson p.no), ("body",.arr body)]

open Surface.Frame in
private abbrev WorkerInstances :=
  Std.HashMap (String × Nat) (List (Substitution.Bindings × Callables))

/-- An instantiation can supply a worker from the caller's file. -/
private def workerInstances (files : Source.Files) : WorkerInstances := Id.run do
  let mut names : WorkerInstances := {}
  for (file,frame) in files.preparedFrames.toList do
    let some e := frame.expansion | continue
    for row in e.sites do
      let source := row.file.getD file
      if row.caller.isEmpty && source == file then continue
      let key := (source,row.number)
      names := names.insert key ((row.caller,frame.scope.calls) :: names.getD key [])
  return names

open Surface Surface.Frame in
/-- Skipped statements lack resolved place bindings. Locate explicit invokes
    and possible shorthand calls using the draft's own operand grammar. -/
private def workerChoices (path : String) (tokens : Array Token) (calls : Callables)
    (instances : WorkerInstances) := Id.run do
  let mut sites := #[]
  for i in [:tokens.size-1] do
    let t := tokens[i]!
    if t.column == 1 || t.line != tokens[i+1]!.line then continue
    if i != 0 && tokens[i-1]!.line == t.line then
      let prev := tokens[i-1]!.text
      let label := prev == ":" && (i == 2 || tokens[i-3]!.line != t.line)
      unless label || prev == "try" do continue
    let cursor : Cursor := {path,tokens,pos := i}
    let .ok (policy,end_) := Pass.finish (CallPrefix.parse false) cursor | continue
    if policy matches .invoke then continue
    let last := tokens[end_.pos-1]!
    if end_.pos > i && last.text == "invoke" then
      sites := sites.push ((t.line,t.column),some (last.line,last.column))
      continue
    if policy matches .infer then
      let some j := Logical.Calls.first? tokens i (Logical.Rows.stop tokens i) | continue
      let name := String.join ((tokens.extract i j).toList.map symbolText)
      let physical := fun (scope : Callables) target =>
        if target != "tail" && Source.Call.direct target then true else
        (scope.find? (Source.Targets.name target)).any fun c =>
          if tokens[j]!.text == "(" then argumentRole cursor c false matches .frame | .tuple _
          else Logical.Calls.atom tokens j
      let selected := fun (env,scope) =>
        let target := Substitution.text name env
        physical scope target || physical calls target
      unless physical calls name || (instances.getD (path,t.line) []).any selected do continue
    sites := sites.push ((t.line,t.column),none)
  return sites

open Surface.Driver in
private def signatures (files : Source.Files) (path : String) (frontend? : Option Surface.Frontend)
    (calls : Surface.Frame.Callables) : Json :=
  let authored := AuthoredFrames.ofFiles files frontend? path calls
  let types := fileTypeNames files calls
  let physical := authored.entries.toArray.map fun (name,c) => frameSignatureInfo calls name c types
  let values := (frontend?.map fun p => scalarSignatureInfos {toFrontend := p}).getD #[]
  .arr ((physical ++ values).map SignatureInfo.report)

private structure ColumnInputs where
  head : Nat
  selector : Nat
  fields : Array String
  first : Nat
  stop : Nat
  cells : Array (Array (Nat × Nat)) := #[]
  rows : Array (Array String) := #[]
  contextual : Bool := true
  deriving ToJson

open Surface Surface.Frame in
private def columnInputs (files : Source.Files) (path : String) (tokens : Array Surface.Token) := Id.run do
  let cell : Parse (Nat × Nat) := do
    let pos := (← get).pos
    if Template.starts tokens pos then
      let (after,head) := Template.entry tokens pos
      modify fun c => {c with pos := after}
      discard (Family.qualified (← referenceFields head.text) false)
    else if (← peek).text == "{" then discard (Family.parameter true)
    else discard Family.rowValue
    return (pos,(← get).pos-1)
  let env := (files.frameImports.getD path {}).includeProvider (files.preparedFrames.getD path {}).localScope
  let scope : Family.Scope := {codes := env.codes, fields? := env.shapes.product?}
  let mut columns : Array ColumnInputs := #[]
  for t in tokens, i in [:tokens.size] do
    unless t.text == "static" do continue
    let splice := tokens[i+1]?.any (·.text == "expand")
    let after := (Logical.Rows.scan tokens t.line false i false
      (fun j => j+1 < tokens.size && tokens[j]!.text != "=>")).1
    -- Interpolated pieces form one binder. Use the original tape for cell edits.
    let words := (rowTemplate (tokens.extract i (after+1))).map fun token =>
      if token.text.contains '{' && !Family.joinedName token.text then
        {token with text := Identifier.privatePrefix ++ token.text} else token
    let .ok (b,head) := Pass.finish (Family.loopHead true splice) {path,tokens:=words} | continue
    let fields := b.fields.map fun name =>
      if Identifier.privateName name then name.drop Identifier.privatePrefix.length else name
    let mark := words[head.pos-1]!
    let pos := Logical.Calls.through tokens.size
      (fun j => tokens[j]!.line != mark.line || tokens[j]!.column != mark.column) (i+head.pos-1)
    let c : Cursor := {path,tokens,pos:=pos+1}
    let inputs (after : Nat) : ColumnInputs :=
      let (first,stop) := match elementClose? tokens i with
        | some close => (after+1,(elementEnd? tokens t.line (after+1) [close]).getD (after+1))
        | none => (after,Logical.Static.limit tokens t.column after)
      {head := i, selector := c.pos, fields,first,stop}
    let width := b.fields.size
    if tokens[c.pos]!.text != "[" then
      let rows := (scope.rows tokens[c.pos]!.text (b.tuple || width > 1) width).toOption.getD #[]
      let contextual := (scope.codes.namedRows? tokens[c.pos]!.text).isSome
      let rows := if contextual || rows.any (·.any (·.contains '_')) then rows else #[]
      columns := columns.push {inputs after with rows,contextual}
      continue
    let .ok (cells,last) := Pass.finish (Family.literalWith width cell) c | continue
    columns := columns.push {inputs last.pos with cells}
  return columns

private def tokens (path source : String) : Except String (Array Surface.Token × Array (Nat × Option (Bool × Bool))) := do
  let rows := (source.splitOn "\n").toArray
  let literal := Source.AssemblyText.literalRows rows
  let mut asm := false
  let mut visible := #[]
  let mut catalogs := #[]
  for (row,i) in rows.zipIdx do
    let r := row.toSubstring
    if Source.Rows.topLevel r then
      asm := Surface.Frame.FamilyDirective.assembly r || Source.RowHead.begins r ["private","asm"]
    let directive := Surface.Frame.FamilyDirective.control r.trimLeft ||
      Surface.Frame.FamilyDirective.invokes r
    let payload := literal.contains i || (asm && !Source.Rows.topLevel r) ||
      (r.trimLeft.front == '|' && !(r.trimLeft.toString.startsWith "||"))
    visible := visible.push (if payload && !directive then "" else row)
    unless payload do
      if let some form := Source.catalogAt? r.trimLeft then
        let layout := if form.isInline then none else some (form.schema?.isNone,Source.staticCodes r.trimLeft)
        catalogs := catalogs.push (i+1,layout)
  return (← Surface.lexFrame path (String.intercalate "\n" visible.toList) 1,catalogs)

/-- Positional separators inserted by draft 491 can carry an inherited edit. -/
private def separators (ts : Array Surface.Token) : Json := Id.run do
  let marked := Surface.Frame.Logical.markedInputs ts
  let mut sites := #[]
  for t in marked, i in [:marked.size] do
    if t.text != "," then continue
    let some next := marked[i+1]? | continue
    if !t.insertedBefore next then continue
    let mode := if marked[i+2]?.any next.insertedBefore then next.text else ""
    sites := sites.push (toJson (t.line,t.column,mode))
  return .arr sites

private def shared (files : Source.Files) (checked : Core.Checked) (exports : Members) : Json :=
  let sites := files.preparedFrames.toList.filterMap fun (file,frame) =>
    frame.expansion.map fun e => (file,Json.arr (e.sites.map (·.migrationSite)))
  let (parents,edges) := callSites checked
  let locations := checked.procs.map fun p => (p.decl.name,p.decl.location,p.decl.isPrivate)
  let (arguments,invocations,callers) := argumentOrigins files
  let symbols := files.names.toList.filterMap fun (file,names) => do
    let unit ← files.declaredModule? file
    let (own,_) := Source.FileNames.ofModule unit ""
    let entries := (names.procedures.toList ++ names.types.bindings.toList).filterMap fun (name,worker) => do
      guard (worker != name && (own.procedures.contains name || own.types.bindings.contains worker))
      return (worker,toJson name)
    return (file,Json.mkObj entries)
  Json.mkObj [("sources",toJson (files.sourceTexts.map Prod.fst)), ("moduleSymbols",Json.mkObj symbols),
    ("templates",toJson exports.templates), ("frameSlots",Json.mkObj exports.frameSlots),
    ("exports",toJson exports.names), ("reexports",toJson files.publicEdges.toList),
    ("callGraph",toJson (locations,edges)),
    ("columns",toJson (fileColumns files)), ("spawn",toJson parents),
    ("arguments",arguments), ("invocations",invocations), ("staticCallers",callers), ("origins",Json.mkObj sites)]

private def fileReport (files : Source.Files) (checked : Core.Checked) (instances : WorkerInstances)
    (path source label : String) (names : Json) (frontend? : Option Surface.Frontend) : Except String Json := do
  let (ts,catalogs) ← tokens path source
  let words := Std.HashSet.ofList (ts.toList.map Surface.Frame.symbolText)
  let builtins := words.toList.filter fun n => Core.reservedTypeName n || (Core.PackedFormat.scalar? n).isSome
  let names := names.mergeObj (Json.mkObj [("builtinTypes",toJson builtins)])
  let braced := Surface.Preamble.present source
  let (views,choices) ← if files.texts.any (·.1 == path) then do
    let calls := (← files.authoringScope path).calls
    let sites := if braced then #[] else workerChoices path ts calls instances
    pure (signatures files path frontend? calls,toJson sites)
    else pure (.arr #[],.arr #[])
  let own := checked.procs.filter fun p =>
    p.decl.origin == label || p.decl.location.startsWith (label ++ ":")
  let labels := (files.surfaceCaptures[path]?.map (·.logicalFiles)).getD #[]
  return Json.mkObj [("labels",toJson labels), ("imports",.arr ((files.importsAt path source).map importInfo)),
    ("bindings", names), ("workerChoices",choices),
    ("braced",toJson braced), ("signatures",views),
    ("embedded",← embedded files path source),
    ("tokens",.arr (ts.pop.map fun t => toJson [t.line,t.column,t.width])),
    ("separators",separators ts),
    ("catalogs",toJson catalogs),
    ("columnInputs",toJson (columnInputs files path ts)),
    ("procedures",toJson (own.map fun p => proc p.decl))]

private def importedTypes (front : Surface.Frontend) (sdk : Option String := none) :
    Except String (List (Surface.UnitSource × Json)) := do
  let mut views := []
  for u in front.graph.modules[1:] do
    unless u.parsed.declarations.all (fun d => Surface.Resolve.isType d.value) do continue
    if front.graph.frames.contains u.parsed.name.text || sdk.any (fun dir => u.path.startsWith (dir ++ "/")) then continue
    let types := front.checked.types
    let iface : Surface.Driver.Interface := {
      moduleName := u.parsed.name.text, root := u.parsed, checked := {types,functions := #[]},
      publicNames := {}, publicTypes := {}}
    let tree := Json.mkObj [("tree",Surface.SyntaxJson.tree u.parsed), ("frames",.arr #[]),
      ("checked",← iface.inspect), ("terminals",toJson types.resources.toList)]
    views := (u,tree) :: views
  return views.reverse

def report (root : String) (libraries : List String) : IO Json := do
  let snapshot ← Source.Snapshot.capture [root] [] {} {frontends? := some {}} (libraries.map System.FilePath.mk)
  let files ← IO.ofExcept snapshot.toFiles.bindFrameImports
  let modules ← IO.ofExcept files.modules
  let checked ← IO.ofExcept <| Compiler.check modules
  let (path,source) := files.texts.head!
  let frontend? := snapshot.frontends?.bind (·[path]?)
  let exports := fileNames files modules (checked.procs.map (·.decl)) id
  let names := (bindings files path checked source path exports).1
  let inspect := fileReport files checked (workerInstances files)
  let report ← IO.ofExcept (inspect path source path names frontend?)
  let providers := frontend?.map (·.providers.toList) |>.getD []
  let quiet := Thunk.mk fun _ => checked.withoutErr
  let plans := providers.map fun (name,p) =>
    let plan := p.toJson.setObjVal! "copiedWord" (toJson p.copiedWord)
    let fixed := (Core.typeApplication p.callee).toOption.any fun target => quiet.get.contains target.1
    (name,plan.setObjVal! "withoutRefusal" (toJson fixed))
  -- A child can use a frame that only its caller loaded. Keep that
  -- owner in scope when observing the child on its own.
  let mut owners := snapshot.inherited
  for (file,grants) in exports.grants do
    let scope := Source.importsFor files.dependencies file
    for path in grants.values do
      unless scope.contains path do
        let owner := System.FilePath.mk path
        let roots := owners.getD file []
        unless roots.contains owner do owners := owners.insert file (roots ++ [owner])
  let inherited := owners.toList.map fun (file,roots) =>
    (file,toJson (roots.map System.FilePath.toString))
  let sdk ← IO.getEnv "VIVE_LIBRARY_ROOT"
  let mut reports := [(path,report.setObjVal! "providerPlans" (Json.mkObj plans))]
  for (child,text) in files.texts.tail do
    if Surface.Preamble.present text || sdk.any (fun dir => child.startsWith (dir ++ "/")) then continue
    -- The linked graph may supply a type that a family only reads in its
    -- caller. Observe that provider on its own before assuming the binding.
    let (scope,lexical) := bindings files child checked text child exports
    if lexical then
      let view ← IO.ofExcept (inspect child text child scope none)
      reports := (child,view) :: reports
  -- Brace imports that only declare types may have no stand-alone entry.
  -- Reuse the names and representations that the importing graph checked.
  if let some front := frontend? then
    for (u,tree) in ← IO.ofExcept (importedTypes front sdk) do
      let scope := (bindings files u.path checked u.source u.label exports).1
      let view ← IO.ofExcept (inspect u.path u.source u.label scope none)
      reports := (u.path,view.setObjVal! "migration" tree) :: reports
  return (shared files checked exports).mergeObj <|
    Json.mkObj [("inherited",Json.mkObj inherited),("files",Json.mkObj reports)]

private def visibleSymbols (m : Surface.Package.Interface) (qualifier : String) :=
  let members := (m.members.keys ++ m.types.keys).map fun n => (n,Surface.Package.memberName m.package m.name n)
  (members ++ m.core.toList ++ m.nominals.toList).map fun (n,id) => (id,toJson (qualifier ++ n))

private def migrationTree (r : Compiler.Package.SourceRequest) (input : Compiler.Package.LoadedSources)
    (disk path source : String) : Except String Json := do
  let isHeader := (r.logicalModules.getD []).any (·.interface == some disk)
  let role := if isHeader then Surface.ModuleRole.interface else .implementation
  let (parsed,pending?) ← Surface.readModuleFile disk source path role
  let m ← input.prepared.scope.module? parsed.name.text
  let index := input.prepared.index?.getD default
  let publicNames := m.members.fold (init := ({} : Std.HashMap String String)) fun names n f =>
    if f.public then names.insert n (Surface.Package.memberName m.package m.name n) else names
  let publicTypes := Std.HashSet.ofList <| m.types.toList.filterMap fun (n,d) =>
    if d.isPublic then some (m.nominals.getD n (Surface.Package.memberName m.package m.name n)) else none
  let view : Surface.Driver.Interface := {
    moduleName := m.name, root := parsed, checked := {types := index.types,functions := index.functions},
    publicNames, publicTypes}
  let checked ← view.inspect true
  -- Pure value units are absent from Source.Files.texts. Read the package
  -- contract and assign each public signature to the file that declares it.
  let sites := Std.HashMap.ofList <| parsed.declarations.toList.filterMap fun d =>
    if d.isPublic then some (m.name ++ "." ++ d.name.text,d.name) else none
  let api ← Surface.Package.appendSignatures r.identity none #[] m
  let localApi := api.filterMap fun info => do
    let site ← sites[info.name]?
    let located := {info with name := site.text, scope := "local", file := path,
                              line := site.line, column := site.column}
    return located.report
  let frames := (pending?.map (·.unit.declarations)).getD #[]
  let rows := frames.map fun d => Json.mkObj [
    ("line",toJson d.header.number), ("column",toJson d.header.column), ("words",toJson d.header.words)]
  let mut symbols := []
  let mut modules := []
  let mut modes := []
  let imports := parsed.imports.foldl (fun all dep => all.insert dep.alias.text dep.path.text) m.imports
  for (alias,key) in imports do
    let .ok imported := input.prepared.scope.module? key | continue
    symbols := symbols ++ visibleSymbols imported (alias ++ ".")
    if imported.package != r.identity then
      modules := (alias,toJson (imported.package,imported.name)) :: modules
      -- A separately admitted callable can have no body in the local index.
      for fn in ← Surface.Package.appendSignatures imported.package none #[] imported do
        let member := fn.name.drop (imported.name.length + 1)
        modes := (alias ++ "." ++ member, toJson (fn.parameters.map fun p => (p.name,p.mode))) :: modes
  let bodies := index.functions.filterMap fun f =>
    if f.decl.value matches .function {body := .statements _, ..} then some f.decl.name.text else none
  let privateNames := (input.prepared.privateNames.getD disk {}).toList.map fun (n,id) => (id,toJson n)
  return Json.mkObj [("tree",Surface.SyntaxJson.tree parsed), ("frames",.arr rows), ("checked",checked),
    ("owners",owners parsed index.types index.ownership), ("terminals",toJson index.types.resources.toList),
    ("api",.arr localApi), ("symbols",Json.mkObj (symbols ++ visibleSymbols m "" ++ privateNames)),
    ("modules",Json.mkObj modules),("modes",Json.mkObj modes),("bodies",toJson bodies)]

open Compiler.Package in
private def packageReport (r : SourceRequest) (input : LoadedSources) (checked : Core.Checked)
    (exports : Members) : IO Json := do
  let root := System.FilePath.mk r.directory
  let mut paths := input.files.sourceTexts.map Prod.fst
  for disk in r.logicalFiles do
    paths := (← IO.FS.realPath (root / disk)).toString :: paths
  -- A braced file listed as a plain source has its own import graph.
  let loose := input.files.texts.filterMap fun (path,text) => do
    guard (Surface.Preamble.present text && !(r.logicalFiles.contains (path.drop (r.directory.length + 1))))
    return path
  let mut frontends : Std.HashMap String Surface.Frontend := {}
  let mut views : Std.HashMap String Json := {}
  unless loose.isEmpty do
    let snapshot ← Source.Snapshot.capture (loose.map System.FilePath.mk) input.files.sourceTexts
      (.ofList input.files.aliases.toList) {frontends? := some {}}
    frontends := snapshot.frontends?.getD {}
    for front in frontends.values do
      for (u,tree) in ← IO.ofExcept (importedTypes front) do
        views := views.insert u.path tree
  let mut reports := []
  let inspect := fileReport input.files checked (workerInstances input.files)
  for path in paths.eraseDups do
    let disk := path.drop (r.directory.length + 1)
    let label := r.identity ++ "/" ++ disk
    let source ← IO.FS.readFile path
    let names := (bindings input.files path checked source label exports).1
    let report ← IO.ofExcept <| inspect path source label names frontends[path]?
    let report ← if Surface.Preamble.present source && r.logicalFiles.contains disk then do
      let tree ← IO.ofExcept (migrationTree r input disk path source)
      pure (report.setObjVal! "migration" tree)
    else pure ((views[path]?).elim report (report.setObjVal! "migration"))
    reports := (path,report) :: reports
  return (shared input.files checked exports).setObjVal! "files" (Json.mkObj reports)

structure PackageInput extends Compiler.Package.SourceRequest where
  exports : List String
  deriving FromJson

/-- Expand a native selector from the package's published catalog. An
    unsuffixed selector can also name a worker from a linked package. -/
private def nativeSelectors (selectors : List String) (image : Compiler.Package.Unit) :
    Core.Result (List (String × List String)) := do
  if selectors.isEmpty then return []
  let mut selected := []
  let available := Std.HashSet.ofList ((image.members.filter (!·.signature.isPrivate)).map (·.signature.name))
  for selector in selectors do
    let [catalog, suffix] := selector.splitOn "::*" | continue
    let some decl := image.headers.findSome? fun m =>
      m.declarations.find? fun d => d.words.take 2 == ["codes",catalog] | continue
    let (_, group) ← Surface.Frame.CodeColumns.declare {} decl
    let names := group.members.toList.filterMap fun (key,_) =>
      let name := key ++ suffix
      if suffix.isEmpty || available.contains name then some name else none
    selected := (selector,names) :: selected
  return selected

/-- The C header exposes each exported worker and its nominal slot types. -/
private def nativeExports (selectors : List String) (checked : Core.Checked)
    : Core.Result (List (String × String) × List (String × String)) := do
  if selectors.isEmpty then return ([],[])
  let names := Std.HashSet.ofList selectors
  let workers := checked.procs.filter fun p => names.contains p.decl.name && !p.decl.isPrivate
  let mut types : Std.HashSet String := {}
  let roots := workers.flatMap fun p => p.decl.args.map (·.ty)
  for ty in ← Core.Native.reachableTypes checked roots do
    types := Core.Ty.foldNamed (fun acc name _ => acc.insert name) types ty
  let records := checked.records.filter fun r => types.contains r.name
  return (records.map (fun r => (r.name,r.origin)), workers.map (fun p => (p.decl.name,p.decl.origin)))

/-- Each package receives exactly the closure selected by the draft manifest reader. -/
def packages (requests : Array PackageInput) : IO Json := do
  let sdk ← Surface.ModuleGraph.libraries
  let mut admitted : Std.HashMap String Compiler.Package.Admitted := {}
  let mut reports := #[]
  let mut catalogs : Std.HashMap String Json := {}
  for entry in requests do
    let request := entry.toSourceRequest
    let deps := request.imports.filterMap (admitted[·]?)
    let units := deps.map (·.product.image)
    let modules := deps.foldl (fun obj d => obj.mergeObj d.sources.logical) (Json.mkObj [])
    let logicalImports := (← IO.ofExcept (Surface.Package.jsonPairs modules)).map Prod.snd
    let r := {request with
      templateImports := some (deps.flatMap (·.sources.templates)),
      logicalImports := some logicalImports}
    let bundled := [sdk.core,sdk.surface].any fun dir => r.directory.startsWith (dir.toString ++ "/")
    IO.eprintln ("VIVE491 " ++ (toJson ["package", r.directory, r.identity]).compress)
    let input ← Compiler.Package.loadSources r units (if bundled then none else some {})
    let result ← input.admit r units []
    admitted := admitted.insert r.identity result
    let label := fun (file : String) => r.identity ++ file.drop r.directory.length
    let exports := fileNames input.files (input.modules ++ units.flatMap (·.headers))
      (result.product.image.members.map (·.signature)) label
    let home := r.identity ++ "/"
    let members := input.modules.flatMap fun m => m.declarations.toList.filterMap fun d => do
      let file ← m.file
      guard (!d.isPrivate && d.emptyValue?.isNone && file.startsWith home)
      let name ← layoutName? d <|> Surface.Frame.TypeNames.declared? d <|>
        d.procedure.map fun p => Source.Targets.name p.name
      guard (d.sourceName?.getD name == name)
      return (r.directory ++ "/" ++ file.drop home.length,name)
    let catalog := Json.mkObj [("members",toJson members), ("columns",toJson (fileColumns input.files)),
      ("exports",toJson exports.names), ("edges",toJson input.files.publicEdges.toList)]
    catalogs := catalogs.insert r.identity catalog
    unless bundled do
      let checked ← IO.ofExcept <| Compiler.Package.link (result.product.image :: units)
      let dependencies := r.imports.map fun key => (key,catalogs[key]!)
      let report ← packageReport r input checked exports
      let selectors ← IO.ofExcept <| nativeSelectors entry.exports result.product.image
      let native ← IO.ofExcept <| nativeExports (entry.exports ++ selectors.flatMap Prod.snd) checked
      let report := report.setObjVal! "nativeExports" (toJson native)
      let report := report.setObjVal! "nativeSelectors" (toJson selectors)
      reports := reports.push (report.setObjVal! "dependencies" (Json.mkObj dependencies))
  return .arr reports

end Migration

def main (args : List String) : IO Unit := do
  if args == ["--packages"] then
    let data ← (← IO.getStdin).getLine
    let requests ← IO.ofExcept (Json.parse data >>= fromJson?)
    IO.println (← Migration.packages requests).compress
  else
    IO.println (← Migration.report args.head! args.tail).compress
