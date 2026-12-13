-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Admission
import Vive.Compiler.Package.Admitted
import Vive.Compiler.Package.Sources
import Vive.Compiler.Package.Promises
import Vive.Compiler.Package.Refinements
import Vive.Core.DeferredIndex

/-! Admit captured modules and check their contracts, effects and expansion reads. -/
namespace Vive.Compiler.Package
open Lean Core

/-- A package template precedes a public file re-export. A visible
    procedure or constructor precedes an implicit fragment call.
    Expansion removes those choices from the checked declarations. -/
private def expansionQueries (r : SourceRequest) (files : Source.Files) : ExpansionQueries := Id.run do
  if r.imports.isEmpty then return {}
  let mut scopes : List (String × Source.LocalNames.Scope) := []
  for (file,f) in files.preparedFrames do
    if f.expansion.isSome && !f.headers.isEmpty then scopes := (file,f.localNames) :: scopes
  let some env := files.texts.findSome? (fun (file,_) => files.frameImports[file]?) | return {}
  let edges := (env.calls.fileScope.map (·.publicImports.get.edges)).getD {}
  if scopes.isEmpty && edges.isEmpty then return {}
  let exposed := edges.fold (init := ({} : Std.HashSet String)) fun paths _ deps => paths.insertMany deps
  let mut templates : Std.HashSet String := {}
  for file in exposed do
    templates := templates.insertMany (files.frameImports.getD file {}).ownInputs.keys
  let mut providers : Std.HashMap String (List String) := {}
  for (name,group) in env.published.candidates.get do
    for f in group do
      if exposed.contains f.file then templates := templates.insert name
      if !scopes.isEmpty && f.statements && !f.assembly then
        providers := providers.insert f.file (name :: providers.getD f.file [])
  let mut imported := []
  for (name,f) in r.templateImports.getD [] do
    templates := templates.erase name
    if f.statements && !f.assembly then imported := name :: imported
  if scopes.isEmpty || (providers.isEmpty && imported.isEmpty) then return {templates}
  -- Pool roots by open prefix, traversing each import diamond only once.
  let select := fun (prefixes : Source.LocalNames.Scope → List String) => Id.run do
    let mut roots : Std.HashMap String (List String) := {}
    for (file,s) in scopes do
      for stem in prefixes s do
        roots := roots.insert stem (file :: files.dependencies.getD file [] ++ roots.getD stem [])
    let mut names : Std.HashSet String := {}
    for (stem,paths) in roots do
      for name in imported do names := names.insert (stem ++ name)
      for file in Source.Reachable.visit edges {} paths do
        for name in providers.getD file [] do names := names.insert (stem ++ name)
    return names
  let exact := select fun _ => [""]
  return {calls := exact.union (select (·.targets.prefixes)), types := exact.union (select (·.types.prefixes)), templates}

/-- A Core implementation may rename the slots of a typed interface.
    Resolve edit positions after expanding logical parameters into carriers. -/
def editPositions (p : Surface.Package.Prepared) : Std.HashMap String (List Nat) :=
  p.signatures.fold (init := {}) fun edits name call =>
    let positions := call.frame.formals.zipIdx.filterMap fun (f,i) =>
      if call.mode f == .edit then some i else none
    if positions.isEmpty then edits else edits.insert name positions

/-- Discover calls from computed tables after expansion and name resolution.
    The usual checker handles unresolved calls and indirect selections. -/
private def tableImports (program : Program) (dep : Unit) : Result (List String) := do
  if !program.procs.any (·.tabulate.isSome) && !dep.members.any (·.signature.tabulate.isSome) then return []
  let own ← ProcedureScope.bind program.procs true
  let scope ← own.addImports (dep.members.map (·.signature))
  let local_ := Analysis.toMap own.procs fun d => (d.name,d)
  let external := Analysis.toMap dep.members fun m => (m.signature.name,m)
  let tables := scope.procs.filter (·.tabulate.isSome)
  let reached ← Analysis.Reachable.reachableFromRoots (tables.map (·.name)) fun n => do
    if let some m := external[n]? then return m.calls
    let some d := local_[n]? | return []
    return d.body.toList.filterMap fun line => do
      let call ← line.content.call?.toOption.join
      let callee ← (scope.resolveCall d.layoutSite (Source.Targets.name call.target)).toOption
      return callee.name
  return reached.filter fun name => (external[name]?).any (·.body.isNone)

abbrev OpenTables := List String → IO (List Member)

/-- Spawn permissions depend on the published ABI. Only hand-written Core
    needs to reconstruct SSA to prove its entry and return ranges. -/
private def checkModuleContracts (image : Unit) (deps : List Unit)
    (surface : Std.HashSet String) (contracts : Refinement.Contracts) : Result _root_.Unit := do
  let sigs := deferredIndex fun _ =>
    SSA.signatures ((image.members ++ deps.flatMap (·.members)).map (·.signature))
  for m in image.members do
    let some body := m.body | continue
    let d := body.decl
    if m.abi.parallel then
      if let some c := contracts[d.name]? then
        unless c.spawn do throw s!"{d.location}: {c.site} requires a spawn effect"
    unless surface.contains d.name do
      checkRefinements (body.open sigs.get) contracts

/-- Display the source identity of a packaged type on refusal. Only replace
    complete identifiers belonging to the loaded modules. -/
private def nominalDiagnostic (scope : Surface.Package.Scope) (message : String) : String := Id.run do
  let mut names : Std.HashMap String String := {}
  for (_,m) in scope.modules do
    for (name,id) in m.nominals do
      if id == Surface.Package.memberName m.package m.name name then
        names := names.insert id (m.origin ++ "." ++ name)
  if names.isEmpty then return message
  let mut out := ""
  let mut word := ""
  for c in message.toList do
    if c.isAlphanum || c == '_' then word := word.push c
    else
      out := (out ++ names.getD word word).push c
      word := ""
  return out ++ names.getD word word

/-- The package builder and editor admit the same units and check the same
    refinements. Only an editor supplies an overlay and retains located syntax. -/
def LoadedSources.admit (loaded : LoadedSources) (r : SourceRequest) (deps : List Unit)
    (old : List (String × Previous)) (openTables? : Option OpenTables := none) (summaries := true) : IO Admitted := do
  let ⟨files,modules,paths,localFiles,prepared,editor⟩ := loaded
  let expanded := if editor then {} else expansionQueries r files
  let infos := prepared.infos.toList
  let rules := prepared.rules
  let origins := Std.HashMap.ofList (infos.flatMap fun input =>
    input.functions.map fun name => (name, r.identity ++ "/" ++ input.origin))
  let hidden := Std.HashSet.ofList (infos.flatMap (·.privateMembers))
  let contracts := Analysis.toMap rules fun c => (c.name,c)
  let surface := Std.HashSet.ofList (infos.flatMap fun o => if o.authoredSurface then o.functions else [])
  let refine := refineMember surface contracts
  let check := fun dep source headers => admitDeclared r.identity ⟨old,r.memoRecords⟩ origins hidden refine
    (editPositions prepared) (r.dataSymbols.getD []) dep source headers summaries
  let report := nominalDiagnostic prepared.scope
  let result ← match openTables? with
    | none => IO.ofExcept ((withDeclarations modules deps check).mapError report)
    | some supply => do
      let (dep,source,headers) ← IO.ofExcept (withDeclarations modules deps fun d s h => pure (d,s,h))
      let wanted := (tableImports source.program dep).toOption.getD []
      let dep ← if wanted.isEmpty then pure dep else do
        let more ← supply wanted
        IO.ofExcept (coalesce (deps ++ [⟨[],[],more,[],[],[]⟩]))
      IO.ofExcept ((check dep source headers).mapError report)
  unless rules.isEmpty do
    IO.ofExcept (checkModuleContracts result.image deps surface contracts)
  if let some contract := r.contract then
    let path := System.FilePath.mk r.directory / contract
    let expected ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
    let units := result.image :: deps
    let published := Promises.publish r.identity (prepared.scope.modules.toList.map Prod.snd)
      (units.flatMap (·.members)) (units.flatMap fun u => u.headers.flatMap (·.declarations.toList)) (units.flatMap (·.slices))
    IO.ofExcept ((Promises.check published expected).mapError fun err => s!"{path}: {err}")
  let children := editor && result.image.members.any (fun m => !m.signature.childWindows.isEmpty)
  return ⟨result,modules,paths,prepared,if children then some (r.identity,deps) else none,localFiles,expanded⟩

def admitSources (r : SourceRequest) (deps : List Unit) (old : List (String × Previous))
    (overlay : Option (Std.HashMap String String) := none) (openTables? : Option OpenTables := none) : IO Admitted := do
  (← loadSources r deps overlay).admit r deps old openTables?

end Vive.Compiler.Package
