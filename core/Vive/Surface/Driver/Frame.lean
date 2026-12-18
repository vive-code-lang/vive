-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Module.TypeNames
import Vive.Core.Declarations.Routes
import Vive.Surface.Authoring.Graph
import Vive.Surface.Driver.FrameBindings
import Vive.Surface.Driver.FrameData
import Vive.Surface.Driver.FrameTypes
import Vive.Surface.Driver.SignatureJson
import Vive.Surface.Driver.Module
import Vive.Surface.Driver.Native
import Vive.Surface.Driver.Fingerprint
import Vive.Compiler.HostCall.Typed
import Vive.Compiler.FrameFacts
import Vive.Compiler.LoopProfile
import Vive.Compiler.ProviderAuthorities
import Vive.Compiler.Package.Admission
import Vive.Surface.Frame.CodeColumns.Source
import Vive.Surface.Frame.Interface.Declaration
import Vive.Surface.Driver.ScalarMain
import Vive.Source.Targets
import Vive.SourceSlots.Names

namespace Vive.Surface.Driver.FrameRequest
open Lean _root_.System

def parse (req : FileRequest) : IO Json := do
  let (files,_) ← capture req
  let (origin,source) :: _ := files.texts | throw (IO.userError "missing frame module")
  let m ← IO.ofExcept <| (files.moduleAt origin source).mapError (Compiler.Diagnostic.file files)
  let name := moduleName files req.path
  return json [("profile","frame"),("module",name),("declarations",.arr <| m.declarations.map fun d =>
    json [("words",toJson d.headerWords),("body",toJson (d.body.map (·.words)))])]

private def publicPosition (m : Source.Module) (name : String) (pos? : Option Nat) : Except String Nat := do
  let some pos := pos? |
    failAt (m.file.getD "<source>") (Site.atPosition 1 1) "S_ENTRY" s!"unknown frame entry {name}"
  let d := m.declarations[pos]!
  if d.isPrivate || d.emptyValue?.isSome then
    failAt (m.file.getD "<source>") (Site.atPosition d.header.number d.header.column) "S_VISIBILITY" s!"private procedure {name} is not a host entry"
  return pos

private def position? (m : Source.Module) (name : String) :=
  m.declarations.findIdx? (·.procedure.any fun p => Source.Targets.name p.name == name)

private def positions (m : Source.Module) : Std.HashMap String Nat := Id.run do
  let mut index : Std.HashMap String Nat := {}
  for d in m.declarations, pos in [:m.declarations.size] do
    if let some p := d.procedure then index := index.insertIfNew (Source.Targets.name p.name) pos
  return index

private def entryDecl (m : Source.Module) (name : String) : Except String Source.Declaration := do
  let pos ← publicPosition m name (position? m name)
  return m.declarations[pos]!

private def executableEntry (m : Source.Module) (name : String) : Except String Source.Declaration := do
  let d ← entryDecl m name
  if d.procedure.get!.name != name then
    failAt (d.header.file.getD "<source>") (Site.atPosition d.header.number d.header.column)
      "S_ENTRY" s!"{name} requires type arguments. Call it from a concrete procedure."
  return d

private def Input.typeNames (i : Input) : Frame.TypeNames :=
  Source.preferredNames (i.files.names.getD i.root.file.get! {}).nominals

private def Input.typeLabel (i : Input) (symbol : String) : Option String :=
  i.typeNames.bindings[symbol]?

/-- Physical slots retain access modes and exit masks. When a logical
    transfer reuses a slot, those masks alone cannot identify the results. -/
private def apiDeclaration (types : Frame.TypeNames) (name : String) (d : Source.Declaration) : Json := Id.run do
  let p := d.procedure.get!
  let sig := displayMembers p.frame
  let sig := if types.isEmpty then sig else types.signature sig
  let paths := Source.inputLabels sig.logical
  let sig := if paths.isEmpty then sig else sig.relabel (fun n => paths.getD n n)
  let frame := json [("name",name),("frame",toJson (d.frameWords sig))]
  let some caller := sig.logical | return frame
  let mut logical := json []
  if !caller.consumed.names.isEmpty then
    logical := json [("take",toJson caller.consumed.names), ("success",toJson caller.success),
      ("failure",toJson caller.failure)]
  if let some defaults := caller.defaults? then
    logical := logical.setObjVal! "defaults" (json (defaults.map fun (n,v) => (n,toJson (toString v))))
  return frame.setObjVal! "logical" logical

private def Input.selectionNames (i : Input) : SelectionNames :=
  let installed := Core.deferredIndex fun _ => i.files.installedModules
  let dir := (_root_.System.FilePath.mk (i.root.file.getD "")).parent.getD "."
  let origin := fun path => installed.get.getD path (Source.relativeImport path dir)
  SelectionNames.ofFiles i.files origin

private def Input.authorities (i : Input) (links : SelectionNames) (metadata : FrameMetadata) (frames : Compiler.FrameNames) :
    Except String (String → Json) := do
  let resident := i.checked.records.any Core.StorageProvider.has
  unless resident || i.checked.procs.any (·.decl.nativeLeaf.isSome) do return fun _ => .arr #[]
  let routes ← if i.checked.methods.isEmpty then pure []
    else i.selection.routes i.checked (i.checked.procs.map (·.decl.name))
  let exposed := i.files.exports.values
  let storage ← if resident then do
    let selected ← Compiler.Package.publicationGraph i.checked i.selection.graph?
    Compiler.Package.storageUses i.checked (Compiler.Package.callbackGraph selected)
  else pure {}
  let sites := i.checked.procs.map fun q =>
    let hooks := storage.getD q.decl.name ([],[])
    let worker := if q.decl.callback.isNone then q.decl else
      i.requirements.get.2.procedures.getD q.decl.name q.decl
    Compiler.ProviderContract.Site.mk worker (Compiler.Package.calls q ++ hooks.1) hooks.2
      (Compiler.Package.callTypes? q) (Compiler.Package.methodSites? q i.checked.methods)
      (Compiler.Package.storageTypes? q.decl)
  let routes := Compiler.Package.StorageUses.routes storage routes
  let types ← fileFrameRoots frames i.files
  let (names,roles) := links.authorityNames exposed (Thunk.mk fun _ => sites.map (·.worker))
    (fun public_ roots => metadata.closure public_ (types ++ roots))
  let hosts := Compiler.ProviderContract.authorities i.checked.records sites routes i.checked.methods links.origin names roles
  let publicWorkers := Std.HashMap.ofList (i.workerNames.toList.map Prod.swap)
  return fun n => hosts.get (publicWorkers.getD n n)

/-- Project the checked requirements into the same vocabulary as the frame.
    Include types that appear only in a forwarded method or property. -/
private def apiFunction (i : Input) (types : Frame.TypeNames) (qualified : Thunk Frame.TypeBindings) (metadata : FrameMetadata)
    (body : String → List (String × Json)) :
    Option (String × String) → Source.Declaration → Json × List String :=
  let (symbols,view) := i.requirements.get
  fun method? d => Id.run do
    let proc := d.procedure.get!
    let name := Source.Targets.name proc.name
    let checked? := view.procedures[symbols.getD name name]?
    let params := if let some p := checked? then p.params else Frame.TypeNames.parameters proc.name
    let (types,used) := frameBindings params proc.frame metadata.aliases? types (some (i.name,qualified))
    let row := apiDeclaration (types.under params) (method?.elim name Prod.snd) d.publicLabels
    let some p := checked? | return (row,used)
    let row := (body p.name).foldl (fun row (key,value) => row.setObjVal! key value) row
    let row := (Compiler.ProviderContract.public? i.checked.records p).elim row (row.setObjVal! "provider")
    let used := used ++ Core.Declarations.typeReferences (p.args.map (·.ty))
    if p.params.isEmpty then return (row,used)
    let selected := method?.elim name fun (receiver,member) => receiver ++ "." ++ member
    let view := match view.caller with
      | some c => if c.names[p.name]? == some selected then view else
        {view with caller := some {c with names := c.names.insert p.name selected}}
      | none => view
    let (requires,more) := apiRequirements types view p
    let row := (row.setObjVal! "type_params" (toJson p.params)).setObjVal! "requires" requires
    return (row,used ++ Core.Declarations.typeReferences more)

/-- An exported receiver can carry methods without publishing their workers as free functions. -/
private def inherentMethods (i : Input) (names : Source.FileExports)
    (display : Source.Declaration → Source.Declaration)
    (describe : Option (String × String) → Source.Declaration → Json × List String) :
    List (String × Json) × List String × List Source.Declaration := Id.run do
  if names.inherent.isEmpty then return ([],[],[])
  let mut workers : Std.HashMap String Source.Declaration := {}
  for m in i.root :: i.dependencies do
    for d in m.declarations do
      if let some p := d.procedure then
        if !d.isPrivate && d.emptyValue?.isNone && p.frame.member.isNone then
          workers := workers.insert (Source.Targets.name p.name) d
  let caller := i.requirements.get.2.caller
  let mut receivers := []
  let mut headers := []
  let mut used := []
  for (receiver,id) in names.nominals do
    let some members := names.inherent[id]? | continue
    let mut rows := #[]
    for (name,target) in members.toList.mergeSort (fun a b => a.1 ≤ b.1) do
      let some d := workers[target]? | continue
      if let some entry := caller.bind (·.names[target]?) then
        rows := rows.push (json [("name",name),("entry",entry)])
        continue
      let d := display d
      headers := d :: headers
      let (row,tys) := describe (some (receiver,name)) d
      rows := rows.push row
      used := tys ++ used
    if !rows.isEmpty then receivers := (receiver,Json.arr rows) :: receivers
  return (if receivers.isEmpty then [] else [("methods",json receivers)],used,headers)

private def frameApi (i : Input) (whole : Bool) : Except String (Array Source.Declaration → Json) := do
  let file := i.root.file.get!
  let names := i.files.exports.getD file {}
  -- The file loader gives local declarations their authored names.
  let hidden : Frame.TypeNames := if i.dependencies.isEmpty then {} else i.files.hiddenTypeNames file (preferExports := true)
  let types : Frame.TypeNames := if i.dependencies.isEmpty then {} else
    let own := Source.preferredNames (i.files.names.getD file {}).own.nominals
    (hidden.insertMany own).insertMany (Source.preferredNames names.nominals)
  let frames ← Compiler.namedFrames i.files (i.root :: i.dependencies) names.nominals (types.bindings.insertMany i.typeNames.bindings)
  let links := i.selectionNames
  let (data,roots) ← if whole then exportedData i links types hidden.bindings else pure ([],[])
  let metadata := frameMetadata i types whole roots hidden.bindings links.spell
  let providers ← i.authorities links metadata frames
  let selections := i.requirements.get.2.checkedSelections i.checked i.workerNames
  let body ← i.bodyFields selections
  let describe := apiFunction i types (.pure hidden.bindings) metadata fun n =>
    let reached := providers n
    let fields := if reached == .arr #[] then body n else ("providers",reached) :: body n
    let definition := links.target n
    if definition == n then fields else ("definition",.str definition) :: fields
  let (symbols,view) := i.requirements.get
  let display := if frames.layouts.isEmpty then id else fun (d : Source.Declaration) =>
    let key := Source.Targets.name d.procedure.get!.name
    let origin := (view.procedures[symbols.getD key key]?).elim (d.header.file.getD file) (·.origin)
    frames.display origin d
  let (methods,used,headers) := if whole then inherentMethods i names display describe else ([],[],[])
  return fun ds =>
    let shown := if frames.layouts.isEmpty then ds else ds.map display
    let entries := shown.map (describe none)
    let selected := used ++ entries.toList.flatMap Prod.snd
    let (layouts,slots) := frames.section (headers ++ shown.toList) (roots ++ selected) whole types.resolve
      (owner? := fun f => if f.origin == file then none else some (links.origin f.origin))
    let bindings := apiBindings i types whole ds selections body
    let stored := (typeRoots slots).map Core.TypeExpr.nominalKey
    let extra := metadata.fields (some bindings) (stored ++ selected)
    let contract := json <| layouts ++ data ++ methods ++ extra ++
      [("profile",Json.str "frame"),("module",.str i.name),("functions",.arr (entries.map Prod.fst))]
    contract.setObjVal! "fingerprint" (toJson (apiFingerprint contract))

private def api (i : Input) (name : Option String) : Except String Json := do
  let view := i.entries.get
  let ds ← match name with
    | some n => pure #[← entryDecl view n]
    | none =>
      let public_ := view.declarations.filter fun d => !d.isPrivate && d.procedure.isSome && d.emptyValue?.isNone
      let named := public_.map fun d => (Source.Targets.name d.procedure.get!.name,d)
      pure ((named.qsort fun a b => a.1 < b.1).map Prod.snd)
  return (← frameApi i name.isNone) ds

private def entryInput (d : Source.Declaration) : Except String α → Except String α :=
  inputResult (d.header.file.getD "<source>") (Site.atPosition d.header.number d.header.column)

private def exportName (target : Source.Declaration) (name : String) : Except String String := do
  unless Identifier.valid name do throw "--export-name needs a plain ASCII identifier"
  Frame.Callable.checkName target.header name
  return name

private def qualifier (stem selected : String) :=
  if stem == selected then stem.push '_' else stem

private def selectedProviders (i : Input) (out : FilePath) : String → Array Source.Declaration :=
  let paths := i.providers.toArray.mapIdx fun n (path : String) =>
    (Source.relativeImport path out,s!"_provider{n}")
  fun selected => paths.map fun (path,name) =>
    let words := ["import",path,"as",qualifier name selected]
    {header := ⟨1,words,i.root.file,1⟩}

private def Input.rootPath (i : Input) (out : FilePath) : Except String String := do
  let file := i.root.file.get!
  unless file.endsWith ".vive" do
    failAt file (Site.atPosition 1 1) "S_IMPORT"
      "This export imports its defining module. Give the source a .vive path and save it or supply it in files on replay."
  return Source.relativeImport (FilePath.mk file) out

/-- A generated main needs file-local protocol imports for its launch grants. -/
private def launchGrants (d : Source.Declaration) (p : Core.Proc) (declarations : Array Source.Declaration) :
    Array Source.Declaration := Id.run do
  let mut ds := declarations
  let c := p.capabilities
  if c.used then
    let edges := [c.entry,c.yes,c.no]
    for lib in p.imports do
      let needed := match lib with
        | .channel => edges.any fun g => g.ends.tx || g.ends.rx
        | .publication => edges.any (·.publication.isSome)
        | .transaction => edges.any (·.transaction.isSome)
      let words := ["import",lib.name]
      if needed && !ds.any (·.header.words == words) then
        ds := ds.push {header := {d.header with content := words}}
  return ds

private def scalarDomains (p : Core.Proc) : List (String × String) :=
  p.args.filterMap fun s => match s.ty with
    | .integer dom => dom.name?.map (fun key => (key,s.name))
    | _ => none

private def domainLabels (scope : Core.TypeScope) (names : Source.Symbols) : Source.Symbols :=
  names.fold (init := ({} : Source.Symbols)) fun acc name key =>
    let (key,label) := match scope.alias? key with
      | some (params,.integer dom) =>
        (dom.name?.getD key, Frame.Interface.applied name (params.map fun _ => "word"))
      | _ => (key,name)
    acc.insert key (Source.preferredSpelling label acc[key]?)

/-- A launcher can name a scalar domain through its issuer or a public alias.
    The entry file may itself select just the procedure. -/
private def Input.launch (i : Input) (out : FilePath) (d : Source.Declaration) (p : Core.Proc)
    (main : Source.Declaration) : Except String Export.Product := do
  let imports := (selectedProviders i out "main").push {header := {d.header with content := ["import",← i.rootPath out,"as","_source"]}}
  let mut ds := launchGrants d p imports
  let mut types : Source.Symbols := {}
  let domains := scalarDomains p
  if !domains.isEmpty then
    let scope := i.files.publicCalls.typeScope
    for (file,_) in i.files.texts do
      let root := file == i.root.file.get!
      let ns := if root then "_source" else s!"_type{ds.size}"
      let names := (i.files.exports.getD file {}).nominals
      let labels := domainLabels scope names
      let before := types.size
      for (key,_) in domains do
        if let some label := labels[key]? then
          types := types.insertIfNew key (ns ++ "." ++ label)
      if !root && types.size != before then
        let installed := i.files.texts.findSome? fun (path,src) =>
          (i.files.importsAt path src).findSome? fun (dep,target) =>
            if file == target && dep.standard then some dep.name else none
        let path := installed.getD (Source.relativeImport file out)
        ds := ds.push {header := {d.header with content := ["import",path,"as",ns]}}
      if domains.all (fun (key,_) => types.contains key) then break
    if let some (_,slot) := domains.find? (!types.contains ·.1) then
      return ← entryInput d (.error s!"A linked launcher needs a public name for the domain of '{slot}'. Publish the domain or a type alias.")
  return ⟨"main",ds.push ((types : Frame.TypeNames).coreBody main)⟩

private def importWords (dep : Source.FileImport) (label : String) : List String :=
  let installed := !dep.relative && dep.name.startsWith "std."
  let path := if installed then dep.name else label
  let implicit_ := if installed then Identifier.short path else (FilePath.mk path).fileStem.getD ""
  let alias := dep.alias.elim [] fun n => if n == implicit_ then [] else ["as",spellName n]
  let picks := dep.selected.toList.map fun (key,n) =>
    if key == n then spellName key else spellName key ++ " as " ++ spellName n
  let selected := if picks.isEmpty then [] else ["(" ++ String.intercalate ", " picks ++ ")"]
  let keyword := if dep.public_ then ["pub","import"] else ["import"]
  keyword ++ [path] ++ alias ++ selected

/-- Captured worker IDs depend on the entry file. Text instead names
    imports and empty-value grants as the next reader will bind them. -/
private def portable (i : Input) (out : FilePath) (ds : Array Source.Declaration) : Array Source.Declaration := Id.run do
  let (file,src) := i.files.texts.head!
  let imported := i.files.importsAt file src
  let factories := i.physical.get.factories
  if imported.isEmpty && factories.isEmpty && i.root.frameNames.isEmpty then return ds
  let names := i.files.names.getD file {}
  let types := i.typeNames
  let qualified := Thunk.mk fun _ => Source.preferredNames (names.nominals.filter fun n _ => n.contains '.')
  let spellings : SignatureNames := {visible := names.nominals,qualified}
  let procedures := Source.preferredNames (names.tables.insertMany names.procedures)
  let labels := Source.preferredNames (.ofList i.root.frameNames)
  let mut result := #[]
  let mut next := 0
  for d in ds do
    if (Source.FileImport.parse? d.header.number d.words).isSome then
      let (dep,path) := imported[next]!
      let words := importWords dep (Source.relativeImport path out)
      next := next + 1
      result := result.push {d with header := {d.header with content := .text words}}
    else
      let name := match d.procedure with
        | some p => p.name
        | none => (Source.recordModifiers d.words).2.2[1]?.getD ""
      let params := Frame.TypeNames.parameters name
      let types := spellings.distinct types "" params
      let scope := types.under params
      let target := fun (app : String) =>
        let key := Source.Targets.name app
        let named := Source.Targets.withName app key
        match factories[key]? with
        | some ty => "..0<" ++ named (types.getD ty ty) ++ ">"
        | none => named (procedures.getD key key)
      let rewrite := fun (worker : Bool) (l : Source.Line) =>
        let row := if worker then scope.coreRow (target ∘ scope.call) l else
          {l with content := .text (Id.run <| Source.Targets.mapApplications l.words (pure ∘ target))}
        if labels.isEmpty then row else {row with content := .text (row.words.map (Source.frameMarker labels))}
      let d := types.declaration d (scope := fun _ => scope)
      let d := Id.run (d.mapCallback (pure ∘ target))
      let header := match d.header.words with
        | "frame" :: n :: fs =>
          {d.header with content := .text ("frame" :: d.sourceName?.getD n :: fs.map types.procedureSlot)}
        | _ => rewrite false d.header
      let procedure := d.procedure.map fun p => {p with frame := p.frame.bindFrames labels}
      let body := d.body.map (rewrite (procedure.isSome && !types.isEmpty))
      result := result.push {d with header,procedure,body}
  return result

/-- Loading source columns rounds decimal cells, decodes bytes and creates
    lookup tables. Keep the compiled declarations for in-memory admission
    and print the source cells for the file reader. -/
private def render (i : Input) (out : FilePath) (entry : String) (ds : Array Source.Declaration) : Except String Export.Product := do
  let hasColumns := fun d => (Frame.CodeColumns.schema? d).isSome
  let product := fun written =>
    {entry,declarations := portable i out written : Export.Product}
  unless ds.any (fun d => d.isColumn || hasColumns d) do return product ds
  let (path,text) := i.files.texts.head!
  let frame := i.files.preparedFrames[path]!
  let codes := frame.localCodes
  let rows := Core.deferredIndex fun _ => Source.Rows.all (frame.expansion.elim text (·.source))
  let columns := Core.deferredIndex fun _ =>
    frame.interfaces.fold (init := ({} : Std.HashMap String (Nat × Source.Declaration))) fun m n (_,_,decls) =>
      decls.foldl (init := m) fun m d =>
        match d.words with
        | ["table",family] => m.insert family (n,d)
        | _ => m
  let mut emitted : Std.HashSet String := {}
  let mut written := #[]
  for d in ds do
    if hasColumns d then
      let family := d.words[1]!
      let some attrs := (codes.group? family).bind (·.attributes)
        | d.header.problem s!"missing source columns for '{family}'"
      written := written.push {d with body := attrs.declaration.body}
    else if d.isCodeColumn then continue
    else if d.isColumn then
      let (family,_) := (Identifier.qualified d.words[1]!).get!
      if emitted.contains family then continue
      let (n,decl) := columns.get[family]!
      written := written.push (Source.NumericTables.authored rows.get[n-1]! decl)
      emitted := emitted.insert family
    else written := written.push d
  return product written

/-- Rename a declaration and references to it, retaining generic arguments. -/
private def rename (declarations : Array Source.Declaration) (before after : String) :=
  let rename := fun n => if n == before then after else n
  let application := Source.Targets.mapName (m := Id) rename
  let rewrite := fun (line : Source.Line) =>
    {line with content := Id.run <| Source.Targets.mapInstruction line.content rename}
  declarations.map fun d => Id.run do
    let d ← d.mapCallback application
    let d := {d with header := rewrite d.header, body := d.body.map rewrite}
    let some p := d.procedure | return d
    let name ← application p.name
    return if name == p.name then d else d.renameProcedure name

/-- An imported procedure keeps the declaration and authority of its defining file. -/
private def Input.linked (i : Input) (out : FilePath) : Except String (Source.Declaration → String → Export.Product) := do
  let path ← i.rootPath out
  let providers := selectedProviders i out
  return fun d alias =>
    let row : Source.FileImport := {
      name := path,relative := true,alias := some (qualifier "_source" alias),
      line := d.header.number,kind := .publish,
      selected := #[(Source.Targets.name d.procedure.get!.name,alias)]}
    let pick := {header := {d.header with content := importWords row path} : Source.Declaration}
    ⟨alias,(providers alias).push pick⟩

private def Input.reservedName (i : Input) (n : String) :=
  let names := i.files.names.getD i.root.file.get! {}
  names.selections.contains n || names.tables.contains n || names.nominals[n]?.any fun key =>
    !i.declarations.byteLayouts.any (·.name == key)

/-- Generated workers share a file with lowered and selected declarations. -/
private def Input.freshWorker (i : Input) (stem : String) : String := Id.run do
  let physical := i.physical.get
  let scope := (i.files.names.getD i.root.file.get! {}).toFileExports
  let mut n := stem
  while physical.occupied n || scope.contains n do n := n.push '_'
  return n

/-- A copied nominal or alias acquires a fresh identity. Sibling products
    must agree even on written type arguments erased by storage expansion. -/
private def Input.sharesTypes (i : Input) : Source.Declaration → Bool :=
  let own := (i.files.names.getD i.root.file.get! {}).own.nominals
  -- Shared signatures can already carry the issuing frame's internal key.
  let keys := Core.deferredIndex fun _ => Source.preferredNames own
  let frame := fun n => own[n]? <|> keys.get[n]?
  let group := fun k => Source.hasMarker k '%' && (Source.frameLabel? frame (k.drop 1)).isSome
  fun d => !own.isEmpty && d.procedure.any fun p =>
    let params := Frame.TypeNames.parameters p.name
    let shared := fun k => group k || (own.contains (Core.TypeExpr.nominalKey k) && !params.contains k)
    (typeRoots (frameTypes p.frame true)).any shared || p.frame.ok.fields.any group || p.frame.err.fields.any group

/-- Emit a portable frame or publish one name from its original file. -/
private def product (i : Input) (out : FilePath) (name : String) (alias : Option String)
    (snapshot := false) : Except String Export.Product := do
  let root ← entryDecl i.entries.get name
  let alias ← alias.elim (pure name) (exportName root)
  let physical := i.physical.get
  let local_ := if alias == name then none else physical.locals[alias]?
  if alias != name then
    let names := i.files.names.getD i.root.file.get! {}
    if names.procedures.contains alias || i.reservedName alias ||
        physical.imported.contains alias || local_.any (!·.isPrivate) then
      failAt i.root.file.get! (Site.atPosition root.header.number root.header.column)
        "S_DUPLICATE" s!"export name {alias} is already in the module or its public imports"
  if i.symbol name != name || (!snapshot && i.sharesTypes root) || physical.retainSource then
    return (← i.linked out) root alias
  let declarations := physical.root.declarations
  if alias == name then return ← render i out name declarations
  -- Only a private worker with no lexical name can still occupy the alias.
  let declarations := if local_.isSome then rename declarations alias (i.freshWorker alias) else declarations
  render i out alias (rename declarations name alias)

/-- Admit the caller beside the already resolved source declarations. Its
    printed form names the same worker through a lexical import if needed. -/
private def Input.caller (i : Input) (name : String) (inputs : Except String (Array Json)) :
    Except String (String × Source.Module × (FilePath → Except String Export.Product)) := do
  let physical := i.physical.get
  let root ← executableEntry i.entries.get name
  let symbol := i.symbol name
  let values ← entryInput root inputs
  let abi ← entryInput root (Compiler.HostCall.prepareWith i.checked symbol values.toList
    (fun s v => Compiler.HostCall.Argument.ofJson s v i.typeLabel))
  let d := (← i.checked.entry symbol).decl
  let main ← entryInput root (scalarMain root.header d abi)
  if physical.imported.contains "main" then
    throw "Standalone execution needs 'main'. Rename the provider's 'main' or make it private."
  -- Move the launcher when the existing name belongs to data or an import.
  let reserved := i.reservedName "main"
  let launch := if reserved then i.freshWorker "main" else "main"
  let inner := if !reserved && physical.locals.contains "main" then i.freshWorker "_frame_main" else "main"
  let ds := if inner == "main" then physical.root.declarations else rename physical.root.declarations "main" inner
  let ds := if symbol == name then ds else launchGrants root d ds
  let caller := (main (if symbol == "main" then inner else symbol)).renameProcedure launch
  let captured := ds.push caller
  return (launch,{i.root with declarations := captured}, fun out => do
    if !physical.retainSource && symbol == name && !reserved then
      -- The worker retains authored aliases. The launcher's locals start
      -- with physical domain identities, which may be private to an import.
      let visible := Thunk.mk fun _ => i.typeNames.bindings
      let hidden := (scalarDomains d).filter fun (key,_) => key.contains '#' && !visible.get.contains key
      if hidden.isEmpty then return ← render i out "main" captured
      let labels := domainLabels i.files.publicCalls.typeScope (i.files.names.getD i.root.file.get! {}).nominals
      if hidden.all (fun (key,_) => labels.contains key) then
        return ← render i out "main" (ds.push ((labels : Frame.TypeNames).coreBody caller))
    i.launch out root d (main ("_source." ++ name)))

private def Input.reference (i : Input) (entry : String) (r : Json) : Except String Json := do
  let symbol := i.symbol entry
  let view := if entry == symbol then i.root else i.entries.get
  let decl ← executableEntry view entry
  let args ← entryInput decl (requestInputs r)
  let host ← Compiler.HostCall.prepareTyped i.checked symbol Core.Checked.reachable
  let bound ← entryInput decl (Compiler.HostCall.bindTyped host args i.typeLabel)
  Compiler.HostCall.runTyped host bound

private inductive GroupOutput where
  | source (out : FilePath) (bundled mapped snapshot : Bool)
  | contracts
  | native (symbols : Array String) (emit : Compiler.Exporter)

/-- All three views select the same public declarations from the checked graph. -/
private def groupEntries (i : Input) (entries : Array String) (output : GroupOutput) :
    Except String (Array Json) := do
  let some first := entries[0]? | return #[]
  let authored := i.entries.get
  let index := if entries.size == 1 then none else some (positions authored)
  let selected ← entries.mapM fun n => publicPosition authored n <| match index with
    | none => position? authored n
    | some index => index[n]?
  let contract ← frameApi i false
  let describe := fun (row : Json) (n : String) (pos : Nat) =>
    row.mergeObj (json [("entry",n),("api",contract #[authored.declarations[pos]!])])
  let roots := entries.zip selected
  match output with
  | .contracts => return roots.map fun (n,pos) => describe (json []) n pos
  | .native symbols emit =>
    unless entries.size == symbols.size do throw "expected one C symbol for each library entry"
    (roots.zip symbols).mapM fun ((name,pos),symbol) => do
      let unit ← (emit (i.symbol name) symbol .external).mapError (Compiler.Diagnostic.file i.files)
      let some header := unit.header | throw s!"missing value-root header for {symbol}"
      let row := json [("code",toJson unit.code),("header",toJson header),("runtime",toJson unit.runtime)]
      return describe row name pos
  | .source out bundled mapped snapshot =>
    let linked := bundled || selected.any (· >= i.root.declarations.size) || i.physical.get.retainSource
    let shared := i.sharesTypes
    let publish := Core.deferredIndex fun _ => i.linked out
    -- All portable entries share one rendering of the relocated module.
    let copy := Core.deferredIndex fun _ =>
      (render i out first i.physical.get.root.declarations).map (productJson · mapped)
    roots.mapIdxM fun idx (n,pos) => do
      let d := authored.declarations[pos]!
      if linked || (!snapshot && shared d) then
        let name := if bundled then s!"bundle_entry_{idx}" else n
        return describe (productJson ((← publish.get) d name) mapped) n pos
      return describe ((← copy.get).setObjVal! "core_entry" (toJson n)) n pos

def handle (op : String) (req : FileRequest) : IO Json := do
  let r := req.options
  let mapped := field? r "includeMap" != some (.bool false)
  -- Supplied text can differ from the file used to resolve its imports.
  let snapshot := (string? r "source").isSome
  let whole := op == "api" && (field? r "entry").isNone
  let i ← load req (retainReaderTypes := whole)
  match op with
  | "export-group" | "api-group" | "native-group" =>
    let entries ← IO.ofExcept <| r.getObjValAs? (Array String) "entries"
    let output ← match op with
      | "native-group" => do
        let symbols ← IO.ofExcept <| r.getObjValAs? (Array String) "symbols"
        let roots := symbols.toList
        let emit ← IO.ofExcept <| Compiler.exporter i.checked roots [] roots (← Compiler.loopPolicy)
        pure (GroupOutput.native symbols emit)
      | "api-group" => pure .contracts
      | _ => do
        let bundled := (r.getObjValAs? Bool "bundle").toOption.getD false
        -- Separate sibling files need one issuer for their shared types.
        pure (.source (← outputDir r) bundled mapped (snapshot && entries.size == 1))
    let rows ← IO.ofExcept <| groupEntries i entries output
    let group := json [("entries",.arr rows),("profile","frame"),("core_admission","checked")]
    unless field? r "includeSources" == some (.bool true) do return group
    let sources := Authoring.CapturedSources.ofFiles i.files i.providers
    return group.mergeObj (← sources.reply)
  | "check" => return json [("status","checked"),("profile","frame"),("core_admission","checked"),
      ("functions",toJson (i.root.declarations.filter (·.procedure.isSome)).size)]
  | "api" => IO.ofExcept (api i (← selectedEntry r))
  | "run" =>
    let entry ← callEntry r
    let result ← IO.ofExcept <| i.reference entry r
    if field? r "observationOnly" == some (.bool false) then
      let p ← IO.ofExcept <| product i (← outputDir r) entry none snapshot
      return (productJson p mapped).setObjVal! "observation" result
    return json [("observation",result)]
  | "emit-core-export" =>
    return productJson (← IO.ofExcept <| product i (← outputDir r) (← callEntry r) (string? r "exportName") snapshot) mapped
  | "emit-core" | "build" =>
    let entry ← callEntry r
    let inputs := requestInputs r
    -- A service can have several result slots or none. Its own executable
    -- frame carries those rows and the original protocol grants.
    let root := i.symbol entry
    let direct := entry == "main" && inputs.toOption.any (·.isEmpty) &&
      (Compiler.checkExecutable i.checked root).isOk
    let (launch,unit,print) ← if direct then pure (root,i.root,fun dir => product i dir entry none snapshot)
      else IO.ofExcept (i.caller entry inputs)
    let report ← if op == "emit-core" || field? r "observationOnly" != some (.bool true) then do
        pure <| productJson (← IO.ofExcept (print (← outputDir r))) mapped
      else pure (json [])
    if op == "emit-core" then return report
    let checked ← if direct then pure i.checked else IO.ofExcept (Compiler.check (unit :: i.dependencies))
    return report.setObjVal! "observation" (← buildCore checked r launch)
  | _ => throw <| IO.userError s!"{req.path}:1:1: S_UNSUPPORTED: {op} does not apply to a frame module"

end Vive.Surface.Driver.FrameRequest
