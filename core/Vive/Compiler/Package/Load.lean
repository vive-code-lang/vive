-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.JsonInput
import Vive.Compiler.Package.Admission
import Vive.Compiler.Package.Admitted
import Vive.Compiler.Package.Sources
import Vive.Compiler.Package.Promises.Declarations

/-! Admit captured modules and publish their declared interfaces. -/
namespace Vive.Compiler.Package
open Lean Core

def SourceRequest.issuer (r : SourceRequest) (p : Surface.Package.Prepared) : Admission.Issuer :=
  {package := r.identity, templateFiles := p.templateFiles}

def Admitted.templateBindings (a : Admitted) :=
  linkedTemplates a.sources.templateBindings a.product.image.templateMembers

/-- Discover calls from computed tables after expansion and name resolution.
    The usual checker handles unresolved calls and indirect selections. -/
private def tableImports (program : Program) (dep : Unit) : Result (List String) := do
  if !program.procs.any (·.tabulate.isSome) && !dep.members.any (·.signature.tabulate.isSome) then return []
  let own ← ProcedureScope.bind program.procs .archive
  let scope ← own.addImports (dep.members.map (·.signature))
  let local_ := Analysis.toMap own.procs fun d => (d.name,d)
  let external := Analysis.toMap dep.members fun m => (m.signature.name,m)
  let tables := scope.procs.filter (·.tabulate.isSome)
  let reached ← Analysis.Reachable.reachableFromRoots (tables.map (·.name)) fun n => do
    if let some m := external[n]? then return m.calls
    let some d := local_[n]? | return []
    return d.body.toList.filterMap fun line => do
      let call ← line.content.call?.toOption.join
      let callee ← (scope.resolveAt d.layoutSite line.issuedIn (Source.Targets.name call.target)).toOption
      return callee.name
  return reached.filter fun name => (external[name]?).any (·.body.isNone)

abbrev OpenTables := List String → IO (List Member)

/-- A saved worker reads layouts from its slots and dispatch keys,
    including methods with no current override. -/
private def promiseReads (identity : String) (modules : List Surface.Package.Interface)
    (units : List Unit) (published : List Promises.Published) (expected : Json) : List String :=
  -- The promise names suppliers. Dependency reads use linked record keys.
  let records := Core.deferredIndex fun _ => Std.HashMap.ofList <|
    units.flatMap fun u => u.records.map fun r => (Surface.Driver.SelectionNames.spell {} r.name,r.name)
  let get := fun (row : Json) k => (row.getObjVal? k).toOption.getD .null
  let layouts := fun (row : Json) =>
    let types := (Surface.Package.jsonPairs (get row "referencedTypes")).toOption.getD []
    types.filterMap fun (name,_) => (records.get[name]?).map ("type/" ++ ·)
  let dispatch := Core.deferredIndex fun _ => Std.HashMap.ofList (Promises.principalWorkers units)
  let reads := fun (row : Json) symbol =>
    match row.getObjVal? "bindings" with
    | .error _ => layouts row
    | .ok b => ("bindings/" ++ dispatch.get.getD symbol symbol) :: layouts b ++ layouts row
  let workers := published.flatMap fun w => reads (get expected w.name) w.worker.signature.name
  let types := Surface.Package.exportedNames identity modules (·.nominals)
  workers ++ types.flatMap fun e =>
    let methods := get (get expected e.name) "methods"
    (e.source.exports.inherent.getD e.symbol {}).toList.flatMap fun (label,key) => reads (get methods label) key

/-- Reads added to the captured source by a successful promise review. -/
def contractReads (r : SourceRequest) (prepared : Surface.Package.Prepared) (image : Unit)
    (deps : List Unit) (expected : Json) : Result (List String) := do
  let units := image :: deps
  let interfaces := prepared.scope.modules.toList.map Prod.snd
  let forms := prepared.templates ++ r.templateImports.getD []
  let bindings := linkedTemplates prepared.templateBindings image.templateMembers ++ r.templateBindings.getD []
  let (published,shapes) := Promises.published r.identity interfaces units forms bindings (some expected)
  Promises.check published expected shapes
  return promiseReads r.identity interfaces units published expected

/-- The package builder and editor admit the same units. Only an editor
    supplies an overlay and retains located syntax. -/
def LoadedSources.admit (loaded : LoadedSources) (r : SourceRequest) (deps : List Unit)
    (old : List (String × Previous)) (openTables? : Option OpenTables := none)
    (summaries := true) (retainWorkers := false) : IO Admitted := do
  let ⟨files,modules,paths,localFiles,prepared,editor⟩ := loaded
  let check := fun dep source headers => do
    let result ← admitDeclared (r.issuer prepared) ⟨old,r.memoRecords⟩
      prepared.origins prepared.hidden (r.dataSymbols.getD []) dep source headers summaries retainWorkers
    return (result,editor && source.program.procs.any (ExclusiveSlices.needsWorker !dep.slices.isEmpty))
  let report := moduleDiagnostic prepared.scope files.names deps
  let (result,children) ← match openTables? with
    | none => IO.ofExcept ((withDeclarations modules deps check).mapError report)
    | some supply => do
      let (dep,source,headers) ← IO.ofExcept (withDeclarations modules deps fun d s h => pure (d,s,h))
      let wanted := (tableImports source.program dep).toOption.getD []
      let dep ← if wanted.isEmpty then pure dep else do
        let more ← supply wanted
        IO.ofExcept (coalesce (deps ++ [⟨[],[],more,[],[],[],none,none⟩]))
      IO.ofExcept ((check dep source headers).mapError report)
  let exposed := prepared.scope.modules.values.filterMap fun m => if m.package == r.identity then some m.exports else none
  let selectors := Promises.issuedSelectors exposed result.image deps
  let admitted : Admitted := ⟨result,modules,paths,prepared,if children then some (r.identity,deps) else none,localFiles,selectors⟩
  let mut prepared := prepared
  if let some contract := r.contract then
    let path := System.FilePath.mk r.directory / contract
    let expected ← JsonInput.readFile path
    let reads ← IO.ofExcept ((contractReads r prepared admitted.image deps expected).mapError fun err => s!"{path}: {err}")
    prepared := {prepared with uses := reads ++ prepared.uses}
  return {admitted with sources := prepared}

def admitSources (r : SourceRequest) (deps : List Unit) (old : List (String × Previous))
    (overlay : Option (Std.HashMap String String) := none) (openTables? : Option OpenTables := none) : IO Admitted := do
  (← loadSources r deps overlay).admit r deps old openTables?

end Vive.Compiler.Package
