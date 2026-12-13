-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Driver.FrameInput
import Vive.Surface.Driver.Module
import Vive.Surface.Driver.Native
import Vive.Surface.Driver.Fingerprint
import Vive.Compiler.HostCall.Typed
import Vive.Surface.Frame.CodeColumns.Source
import Vive.Surface.Frame.Interface.Declaration
import Vive.Surface.Driver.ScalarMain
import Vive.Source.Targets
import Vive.SourceSlots.Names

namespace Vive.Surface.Driver.FrameRequest
open Lean _root_.System

def parse (path : FilePath) (text : String) (r : Json) : IO Json := do
  let (files,_) ← capture path text r
  let (origin,source) :: _ := files.texts | throw (IO.userError "missing frame module")
  let m ← IO.ofExcept (files.moduleAt origin source)
  let name := Frame.moduleName path.toString text
  return json [("profile","frame"),("module",name),("declarations",.arr <| m.declarations.map fun d =>
    json [("words",toJson d.header.words),("body",toJson (d.body.map (·.words)))])]

private def publicPosition (m : Source.Module) (name : String) (pos? : Option Nat) : Except String Nat := do
  let some pos := pos? |
    failAt (m.file.getD "<source>") (Site.atPosition 1 1) "S_ENTRY" s!"unknown frame entry {name}"
  let d := m.declarations[pos]!
  if d.isPrivate || d.emptyValue?.isSome then
    failAt (m.file.getD "<source>") (Site.atPosition d.header.number d.header.column) "S_VISIBILITY" s!"private procedure {name} is not a host entry"
  return pos

private def position? (m : Source.Module) (name : String) :=
  m.declarations.findIdx? (·.procedure.any (·.name == name))

private def positions (m : Source.Module) : Std.HashMap String Nat := Id.run do
  let mut index : Std.HashMap String Nat := {}
  for d in m.declarations, pos in [:m.declarations.size] do
    if let some p := d.procedure then index := index.insertIfNew p.name pos
  return index

private def entryDecl (m : Source.Module) (name : String) : Except String Source.Declaration := do
  let pos ← publicPosition m name (position? m name)
  return m.declarations[pos]!

private def frameApi (i : Input) (ds : Array Source.Declaration) : Json :=
  let contract := json [("profile","frame"),("module",i.name),
    ("functions",.arr (ds.map fun d => json [("name",d.procedure.get!.name),("frame",toJson d.frameWords)]))]
  contract.setObjVal! "fingerprint" (toJson (apiFingerprint contract))

private def api (i : Input) (name : Option String) : Except String Json := do
  let ds ← match name with
    | some n => pure #[← entryDecl i.root n]
    | none => pure (i.root.declarations.filter fun d => !d.isPrivate && d.procedure.isSome && d.emptyValue?.isNone)
  return frameApi i ds

private def entryInput (d : Source.Declaration) : Except String α → Except String α :=
  inputResult (d.header.file.getD "<source>") (Site.atPosition d.header.number d.header.column)

private def Physical.publishes (m : Physical) (name : String) :=
  (m.locals[name]?).any (!·.isPrivate)

/-- Reserve the bare linker name. Header bounds belong on the new
    declaration, while the tail target takes only the type parameters. -/
private def Physical.forward (m : Physical) (target : Source.Declaration) (alias : String) (qualifier := "") :
    Except String Source.Declaration := do
  let target := target.publicLabels
  let proc := target.procedure.get!
  let original ← Core.declaredProc proc.name
  let name ← (SourceSlots.identifier (Source.Targets.name alias)).mapError ("--export-name: " ++ ·)
  let symbol := name ++ proc.name.drop original.name.length
  unless alias == name || alias == symbol do
    throw s!"--export-name must keep the type parameters of {proc.name}. Use {name}."
  -- Importing a named module moves its own public symbols into its namespace.
  let reexport := !qualifier.isEmpty && symbol == proc.name
  let qualified := !qualifier.isEmpty && name.startsWith qualifier && m.publishes (name.drop qualifier.length)
  if qualified || (!reexport && m.occupied name) then
    failAt (m.root.file.getD "<source>") (Site.atPosition target.header.number target.header.column)
      "S_DUPLICATE" s!"export name {name} is already in the module or its public imports"
  return {
    header := {target.header with content := ["proc", symbol] ++ target.frameWords}
    body := #[{target.header with content := ["tail",Frame.Interface.applied (qualifier ++ original.name) original.params]}]
    procedure := some {proc with name := symbol} }

private def selectedProviders (i : Input) (out : FilePath) : Array Source.Declaration :=
  if i.providers.isEmpty then #[] else
    let paths := i.providers.map fun (path : String) => Program.relativeImport path out
    #[{header := ⟨1,"providers" :: paths,i.root.file,1⟩}]

/-- Imported identities are relative to the generated file. Use the root's
    public spellings for types it exports, and relocate physical symbols
    for other types in a forwarding signature or scalar local. -/
private def Input.linkedTypes (i : Input) (out : FilePath) : Frame.TypeNames := Id.run do
  let mut types := {}
  for (file,ns) in i.files.names do
    if ns.own.nominals.isEmpty then continue
    let stem := Source.FileNames.modulePrefix (Source.relativeImport file out)
    for (name,symbol) in ns.own.nominals do
      types := types.insert symbol (stem ++ name)
  for (name,symbol) in (i.files.exports.getD i.root.file.get! {}).nominals do
    types := types.insert symbol ("_source." ++ name)
  return types

private structure Imports where
  providers : Array Source.Declaration
  path : String
  types : Frame.TypeNames

private def Input.imports (i : Input) (out : FilePath) : Imports :=
  ⟨selectedProviders i out, Program.relativeImport (FilePath.mk i.root.file.get!) out, i.linkedTypes out⟩

/-- Builtin protocol imports are file-local. A forwarding file needs
    the libraries named by the selected frame's three authority states. -/
private def Physical.dependencies (m : Physical) (imports : Imports) (d : Source.Declaration) :
    Array Source.Declaration := Id.run do
  let dep := fun path => ({header := {d.header with content := ["import",path]}} : Source.Declaration)
  let mut ds := imports.providers.push {header := {d.header with content := ["import",imports.path,"as","_source"]}}
  let p := m.locals[Source.Targets.name d.procedure.get!.name]!
  let c := p.capabilities
  if c.used then
    let edges := [c.entry,c.yes,c.no]
    for lib in p.imports do
      let needed := match lib with
        | .channel => edges.any fun g => g.ends.tx || g.ends.rx
        | .publication => edges.any (·.publication.isSome)
        | .transaction => edges.any (·.transaction.isSome)
      if needed then ds := ds.push (dep lib.name)
  return ds

/-- Re-admission needs both the selected file and any explicit qualifier
    that gave its public procedures their module identity. -/
private def relocated (i : Input) (out : FilePath) (decls : Array Source.Declaration) : Array Source.Declaration := Id.run do
  let (file,src) := i.files.texts.head!
  let mut ds := decls
  let imports := ds.zipIdx.filter fun (d,_) => (Source.FileImport.parse? d.header.number d.words).isSome
  for (d,index) in imports, (dep,path) in i.files.importsAt file src do
    let alias := dep.alias.elim [] fun name => ["as",name]
    let directive := if dep.kind == .provider then "providers" else "import"
    let header := {d.header with content := [directive,Program.relativeImport path out] ++ alias}
    ds := ds.set! index {d with header}
  return selectedProviders i out ++ ds

private def importWords (dep : Source.FileImport) (label : String) : List String :=
  let installed := !dep.relative && dep.name.startsWith "std."
  let path := if installed then dep.name else label
  let implicit_ := if installed then Identifier.short path else (FilePath.mk path).fileStem.getD ""
  let alias := dep.alias.elim [] fun n => if n == implicit_ then [] else ["as",n]
  let picks := dep.selected.toList.map fun (key,n) => if key == n then key else key ++ " as " ++ n
  let selected := if picks.isEmpty then [] else ["(" ++ String.intercalate ", " picks ++ ")"]
  let keyword := if dep.public_ then ["pub","import"] else ["import"]
  keyword ++ [path] ++ alias ++ selected

/-- Write a name that resolves in the original lexical scope. Prefer a
    shorter selection when several names refer to the same declaration. -/
private def spellings (symbols : Source.Symbols) : Source.Symbols :=
  symbols.fold (init := {}) fun names label symbol =>
    match names[symbol]? with
    | some n =>
      if n.length < label.length || (n.length == label.length && compare n label != .gt) then names
      else names.insert symbol label
    | none => names.insert symbol label

/-- Captured worker IDs depend on the entry file. Text instead names
    imports and empty-value grants as the next reader will bind them. -/
private def portable (i : Input) (ds : Array Source.Declaration) : Array Source.Declaration := Id.run do
  if i.physical.get.retainSource then return ds
  let (file,src) := i.files.texts.head!
  let imported := i.files.importsAt file src
  let env := (i.files.frameImports.getD file {}).calls
  let local_ := i.files.preparedFrames[file]?.map (·.scope.calls.emptyOwners)
  let grants := env.emptyOwners.insertMany (local_.getD {}).toList
  if imported.isEmpty && grants.isEmpty then return ds
  let names := i.files.names.getD file {}
  let types : Frame.TypeNames := spellings names.nominals
  let procedures := spellings (names.tables.insertMany names.procedures)
  let factories := Std.HashMap.ofList (grants.toList.map Prod.swap)
  let target := fun (app : String) =>
    let key := Source.Targets.name app
    let args := app.drop key.length
    match factories[key]? with
    | some ty => "..0<" ++ types.getD ty ty ++ args ++ ">"
    | none => procedures.getD key key ++ args
  let rewrite := fun (l : Source.Line) =>
    {l with content := .text (Id.run <| Source.Targets.mapApplications l.words (pure ∘ target))}
  let mut result := #[]
  let mut next := 0
  for d in ds do
    if let some dep := Source.FileImport.parse? d.header.number d.words then
      let words := importWords imported[next]!.1 dep.name
      next := next + 1
      result := result.push {d with header := {d.header with content := .text words}}
    else
      let d := types.coreBody (types.declaration d)
      let d := Id.run (d.mapCallback (pure ∘ target))
      result := result.push {d with header := rewrite d.header, body := d.body.map rewrite}
  return result

/-- Loading source columns rounds decimal cells, decodes bytes and creates
    lookup tables. Keep the compiled declarations for in-memory admission
    and print the source cells for the file reader. -/
private def render (i : Input) (entry : String) (ds : Array Source.Declaration) : Except String Export.Product := do
  let hasColumns := fun d => (Frame.CodeColumns.schema? d).isSome
  let product := fun written =>
    {entry,declarations := ds,write := fun (out : Export.Document) => out.declarations (portable i written) : Export.Product}
  unless ds.any hasColumns do return product ds
  let path := i.files.texts.head!.1
  let scope ← match i.files.declaredModule? path with
    | some m => Source.FrameInterface.ofModule m
    | none => pure i.files.preparedFrames[path]!.localScope
  let mut generated : Std.HashSet String := {}
  let mut written := #[]
  for d in ds do
    if hasColumns d then
      let family := d.words[1]!
      let some attrs := (scope.codes.group? family).bind (·.attributes)
        | d.header.problem s!"missing source columns for '{family}'"
      written := written.push {d with body := attrs.declaration.body}
      for (name,_) in ← Frame.CodeColumns.tables d do generated := generated.insert name
    else
      if let "table" :: name :: _ := d.words then
        if generated.contains name then continue
      written := written.push d
  return product written

/-- Keep the local main callable under a fresh name, including its type parameters. -/
private def renameMain (declarations : Array Source.Declaration) (inner : String) :
    Except String (Array Source.Declaration) := do
  let rename := fun (n : String) =>
    if Source.Targets.name n == "main" then inner ++ n.drop "main".length else n
  let rewrite := fun (line : Source.Line) =>
    {line with content := Id.run <| Source.Targets.mapInstruction line.content (pure ∘ rename)}
  declarations.mapM fun d => do
    let d ← d.mapCallback (pure ∘ rename)
    let d := {d with header := rewrite d.header, body := d.body.map rewrite}
    let some p := d.procedure | return d
    let name := rename p.name
    return if name == p.name then d else d.renameProcedure name

private def Input.aliased (i : Input) (declarations : Array Source.Declaration)
    (root : Source.Declaration) (alias qualifier : String) : Except String Export.Product := do
  let name := root.procedure.get!.name
  if alias == name && qualifier.isEmpty then return ← render i name declarations
  let worker ← i.physical.get.forward root alias qualifier
  render i worker.procedure.get!.name (declarations.push worker)

/-- Emit a portable frame or import the original defining context. -/
private def product (i : Input) (out : FilePath) (name : String) (alias : Option String) : Except String Export.Product := do
  let physical := i.physical.get
  let root ← entryDecl physical.root name
  let alias := alias.getD name
  unless physical.retainSource do return ← i.aliased (relocated i out physical.root.declarations) root alias ""
  let imports := i.imports out
  i.aliased (physical.dependencies imports root) (imports.types.declaration root) alias "_source."

/-- Admit the caller beside the already resolved source declarations. Its
    printed form names the same worker through a lexical import if needed. -/
private def Input.caller (i : Input) (name : String) (inputs : Except String (Array Json)) :
    Except String (Source.Module × (FilePath → Except String Export.Product)) := do
  let physical := i.physical.get
  let root ← entryDecl physical.root name
  let values ← entryInput root inputs
  let abi ← entryInput root (Compiler.HostCall.prepareWith i.checked name values.toList Compiler.HostCall.Argument.ofJson)
  let d := (← i.checked.entry name).decl
  let main ← entryInput root (scalarMain root.header d abi)
  let inner ← Export.boundName physical.imported physical.occupied "_frame_main"
  let ds ← if physical.locals.contains "main" then renameMain physical.root.declarations inner
    else pure physical.root.declarations
  let captured := ds.push (main (if name == "main" then inner else name))
  return ({i.root with declarations := captured}, fun out =>
    let printed := if physical.retainSource then
        let imports := i.imports out
        (physical.dependencies imports root).push (imports.types.coreBody (main ("_source." ++ name)))
      else relocated i out captured
    render i "main" printed)

private def graph (i : Input) : IO Json := do
  let sources := i.sources
  let libraries ← ModuleGraph.libraries
  let functions := i.root.declarations.filterMap fun d => d.procedure.map fun p =>
    json [("name",json [("text",p.name),("line",toJson d.header.number),("column",toJson d.header.column)]),
          ("public",toJson (!d.isPrivate)),("body",.null)]
  let outline := json [("module",i.name),("functions",.arr functions),("imports",sources.imports)]
  return json [("profile","frame"),("root",outline),("files",sources.filesJson libraries),("limits",json []),
               ("capture",toJson sources.capture)]

private def Input.reference (i : Input) (entry : String) (r : Json) : Except String Json := do
  let decl ← entryDecl i.root entry
  let args ← entryInput decl (requestInputs r)
  let host ← Compiler.HostCall.prepareTyped i.checked entry
  let bound ← entryInput decl (Compiler.HostCall.bindTyped host args)
  Compiler.HostCall.runTyped host bound

/-- Physical projection preserves declaration positions. Each bundle worker
    forwards the physical frame and describes its authored counterpart. -/
private def groupEntries (i : Input) (out : FilePath) (entries : Array String)
    (bundled mapped : Bool) : Except String (Array Json) := do
  let some first := entries[0]? | return #[]
  let index := if entries.size == 1 then none else some (positions i.root)
  let select := fun n => publicPosition i.root n <| match index with
    | none => position? i.root n
    | some index => index[n]?
  let describe := fun (row : Json) (n : String) (pos : Nat) =>
    row.mergeObj (json [("entry",n),("api",frameApi i #[i.root.declarations[pos]!])])
  let physical := i.physical.get
  unless bundled || physical.retainSource do
    -- Separate exports select different entries in the same relocated module.
    let doc := productJson (← product i out first none) mapped
    return ← entries.mapM fun n => do
      return describe (doc.setObjVal! "core_entry" (toJson n)) n (← select n)
  let imports := i.imports out
  let qualifier := "_source."
  entries.mapIdxM fun idx n => do
    let pos ← select n
    let d := imports.types.declaration physical.root.declarations[pos]!
    let declarations := physical.dependencies imports d
    let p ← if bundled then do
        let worker ← physical.forward d s!"bundle_entry_{idx}" qualifier
        pure (Export.render worker.procedure.get!.name (declarations.push worker))
      else i.aliased declarations d n qualifier
    return describe (productJson p mapped) n pos

def handle (path : String) (source : String) (op : String) (r : Json) (mapped : Bool) : IO Json := do
  let i ← load path source r
  match op with
  | "authoring-graph" => graph i
  | "export-group" =>
    let entries ← IO.ofExcept <| r.getObjValAs? (Array String) "entries"
    let bundled := (r.getObjValAs? Bool "bundle").toOption.getD false
    let out ← outputDir r
    let rows ← IO.ofExcept <| groupEntries i out entries bundled mapped
    return json [("entries",.arr rows),("bindings",json []),("profile","frame"),("core_admission","checked")]
  | "check" => return json [("status","checked"),("profile","frame"),("core_admission","checked"),
      ("functions",toJson (i.root.declarations.filter (·.procedure.isSome)).size)]
  | "api" | "inspect" => IO.ofExcept (api i (string? r "entry"))
  | "run" =>
    let entry ← callEntry r
    let result ← IO.ofExcept <| i.reference entry r
    if field? r "observationOnly" == some (.bool false) then
      let p ← IO.ofExcept <| product i (← outputDir r) entry none
      return executionJson r p result
    return json [("observation",result)]
  | "emit-core-export" | "emit-core-unit" =>
    return productJson (← IO.ofExcept <| product i (← outputDir r) (← callEntry r) (string? r "exportName")) mapped
  | "emit-core" | "build" =>
    let entry ← callEntry r
    let inputs := requestInputs r
    -- A service can have several result slots or none. Its own executable
    -- frame carries those rows and the original protocol grants.
    let direct := entry == "main" && inputs.toOption.any (·.isEmpty) &&
      (Compiler.checkExecutable i.checked).isOk
    let (unit,print) ← if direct then pure (i.root,fun dir => product i dir entry none)
      else IO.ofExcept (i.caller entry inputs)
    let report ← if op == "emit-core" || field? r "observationOnly" != some (.bool true) then do
        pure <| productJson (← IO.ofExcept (print (← outputDir r))) mapped
      else pure (json [])
    if op == "emit-core" then return report
    let checked ← if direct then pure i.checked else IO.ofExcept (Compiler.check (unit :: i.dependencies))
    return report.setObjVal! "observation" (← buildCore checked r "frame")
  | _ => throw <| IO.userError s!"{path}:1:1: S_UNSUPPORTED: {op} does not apply to a frame module"

end Vive.Surface.Driver.FrameRequest
