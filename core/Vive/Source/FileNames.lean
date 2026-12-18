-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Exports
import Vive.Source.Procedure
import Vive.Surface.Frame.Tables
import Vive.Surface.Frame.CallScope.Storage
import Vive.Surface.Frame.Codes.Data
import Vive.Surface.Frame.Operands.Wire

namespace Vive.Source

/-- Published, selected and file-local names refer to declarations by
    identity. A local qualifier has no effect on the provider's symbols. -/
structure FileNames extends FileExports where
  types : Surface.Frame.TypeNames := {}
  own : FileExports := {}
  published : FileExports := {}
  deriving Inhabited

namespace FileNames

def modulePrefix (mod : String) := "#`module_" ++ Identifier.component mod ++ "_"

def declarationSymbol (names : FileNames) (n : String) := names.own.procedures.getD n n

/-- The declaration and physical calls to its columns share the new
    identity assigned when this file is imported. -/
def tableTarget? (names : FileNames) (n : String) : Option String := do
  if names.own.tables.isEmpty && names.own.codes.isEmpty then none
  if let some id := names.own.tables[n]? then return id
  let (owner,field) ← Identifier.qualified n
  let id ← names.own.tables[owner]? <|> names.own.codes[owner]?
  return (Surface.ColumnName.mk id field).qualified

def symbol (names : FileNames) (n : String) :=
  (Targets.bound? n <|> names.procedures[n]? <|> names.tables[n]? <|> names.tableTarget? n).getD n

def methodBindings (ns : FileNames) (selected : Targets.Methods) : Symbols :=
  selected.map fun _ (target,_) =>
    ns.symbol ((Surface.Frame.interfaceTarget? ns.protocols target).getD target)

/-- A template retains its provider's selections and its own private members. -/
def definition (ns : FileNames) (selected : Targets.Methods) : FileExports :=
  let own := {ns.own with inherent := ns.inherent}.indexMethods
  {ns.toFileExports with methods := ns.methodBindings selected, inherent := own.inherent}

def privateInterface (ns : FileNames) (name : String) :=
  ns.own.protocols.contains name && !ns.published.protocols.contains name

def interface? (ns : FileNames) (s : Surface.Frame.Callables) (name : String) : Option Surface.Frame.Callable := do
  let member ← ns.protocols[name]?.bind List.head?
  let key ← ns.procedures[name ++ "_" ++ member]?
  if ns.privateInterface name then s.privateCalls[key]? else s.shared[key]?

def calls (names : FileNames) (s : Surface.Frame.Callables) : Surface.Frame.Callables :=
  let localTypes := Std.HashMap.ofList (names.own.nominals.toList.map Prod.swap)
  let lookup := fun receiver method => do
    if let some name := localTypes[receiver]? then
      let key := name ++ "_" ++ method
      if names.own.procedures.contains key then return key
    let methods ← names.inherent[receiver]?
    return Targets.bound (← methods[method]?)
  {s with protocols := names.protocols, inherent? := some lookup, nominals := names.types}

/-- Physical `..0` selects a declared owner. Its arguments can refer
    to the caller's type parameters. -/
private def initializer? (names : FileNames) (caller : Thunk Surface.Frame.Callables) (ty : String) :=
  let scope := caller.get
  let n := Targets.name ty
  let owner := scope.captured.getD n (names.nominals.getD n n)
  scope.emptyWorker? (Targets.withName ty n owner) true

private def bindTarget (grant : String → Option String) (site : Line) (resolve : String → Except String String)
    (target : String) : Except String String := do
  let n := Targets.name target
  if n != "..0" then return Targets.withName target n (← resolve n)
  let [ty] ← Core.TypeExpr.applicationArgs target "..0" | site.problem "expected ..0<Type>"
  let some worker := grant ty | site.problem s!"'{ty}' does not grant derive zero"
  return worker

def bindLine (grant : String → Option String) (site : Line) (resolve : String → Except String String) :
    Except String Line := do
  let .text words := site.content |
    return {site with content := ← Targets.mapInstruction site.content resolve}
  let words ← Targets.mapApplications words (bindTarget grant site resolve)
  return {site with content := .text words}

/-- A template can issue a private call in the file that defined it.
    The linker and source replay use the same worker and issuing file. -/
def privateTarget? (calls : Surface.Frame.Callables) (name : String) : Option (String × String) := do
  let id ← Targets.bound? name
  unless calls.privateCalls.contains id do return (id,← calls.tables.privateOrigins[id]?)
  let worker := Text.before id '@'
  return (worker,id.drop (worker.length+1))

/-- Keep empty positions in an issued row. Its operands can have
    the same spelling while denoting different private workers. -/
def grants (calls : Surface.Frame.Callables) (targets : List String) :=
  let files := targets.map fun n => (privateTarget? calls n).map Prod.snd
  if files.any Option.isSome then files.toArray else #[]

/-- Record grants before the linked operands lose their private identities. -/
def issuedRows (calls : Surface.Frame.Callables) (d : Declaration) := Id.run do
  let mut callSites := d.callSites
  unless calls.privateCalls.isEmpty && calls.tables.privateOrigins.isEmpty do
    let rows := if d.words.head? == some "bind" then #[{d.header with content := .text d.words}] else d.body
    for h : i in [:rows.size] do
      let files := grants calls (Targets.ofInstruction rows[i].content)
      unless files.isEmpty do callSites := callSites.push (i,files)
  return callSites

/-- A record fixes its cleanup name before procedure names are assigned.
    Include local private disposers as well as literal template workers. -/
def delegateIssuer? (calls : Surface.Frame.Callables) (d : Declaration) : Option String := do
  let i ← workerOperand? d.header.words
  let n := Targets.name (← d.header.words[i]?)
  if let some (_,owner) := privateTarget? calls n then return owner
  guard ((recordModifiers d.header.words).2.2.head? == some "record")
  let c ← calls.own[n]?
  guard (c.origin.words.head? == some "private")
  c.modulePath

/-- Keep the authored grant and clause rows. Only lookup uses the module key. -/
def linkFrame (names : FileNames) (d : Declaration) : Declaration :=
  match d.header.words with
  | "frame" :: name :: fields =>
    let key := names.own.nominals.getD name name
    if key == name then d else
      {d with sourceName? := some (d.sourceName?.getD name)
              header := {d.header with content := .text ("frame" :: key :: fields)}}
  | _ => d

/-- Rewrite only call operands, callback targets and the declaration
    itself. A place or a field can use the same spelling independently. -/
def linkDeclaration (names : FileNames) (calls : Surface.Frame.Callables) (d : Declaration) :
    Except String Declaration := do
  if d.words.head? == some "frame" then return names.linkFrame d
  let resolve := fun (site : Line) (n : String) => do
    if let some (worker,_) := privateTarget? calls n then return worker
    let n := (calls.memberTarget? n).getD n
    if let some reason := calls.missingImport? n then site.problem reason
    return names.symbol n
  let caller := Thunk.mk fun _ => d.procedure.elim calls fun p => (calls.enter p.name {}).1
  let grant := initializer? names caller
  let rename := fun (l : Line) => bindLine grant l (resolve l)
  if let ["import",label,"as",alias] := d.words then
    return {d with header := {d.header with content := ["import",names.imports.getD alias label]}}
  if let ["import","proc",name] := d.words then
    return {d with header := {d.header with content := ["import","proc",names.symbol name]}}
  if let "table" :: name :: _ := d.words then
    let key := (names.tableTarget? (d.sourceName?.getD name)).getD name
    let words := d.header.words.set (d.header.words.idxOf "table" + 1) key
    let tableType? := d.tableType?.map fun
      | .rows offsets width => TableType.rows (names.own.tables.getD offsets offsets) width
      | ty => ty
    let sourceName? := if key == name then d.sourceName? else some (d.sourceName?.getD name)
    return {d with header := {d.header with content := .text words},tableType?,sourceName?}
  let sites := issuedRows calls d
  let callSites := (delegateIssuer? calls d).elim sites fun file => sites.push (0,#[some file])
  let d ← d.mapCallback (bindTarget grant d.header (resolve d.header))
  let d := {d with callSites}
  let body ← d.body.mapM rename
  if let some p ← d.procedure? then
    let n := Targets.name p.name
    let target := names.declarationSymbol n
    if n == target then return {d with body}
    return {d.renameProcedure (Targets.withName p.name n target) with body, sourceName? := some (d.sourceName?.getD n)}
  return {d with header := ← rename d.header,body}

def link (names : FileNames) (unit : Module) (calls : Surface.Frame.Callables := {}) : Except String Module := do
  let declarations ← unit.declarations.mapM (names.linkDeclaration calls)
  let byteNames := if calls.byteLayouts.isEmpty then [] else
    names.nominals.fold (init := []) fun out label key =>
      if calls.byteLayouts.contains key then (label,key) :: out else out
  return {unit with declarations,byteNames? := some byteNames}

end FileNames
end Vive.Source
