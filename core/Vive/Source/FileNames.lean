-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Exports
import Vive.Source.Procedure
import Vive.Surface.Frame.Tables
import Vive.Surface.Frame.CallScope.Storage

namespace Vive.Source

/-- Published, selected and file-local names refer to declarations by
    identity. A local qualifier has no effect on the provider's symbols. -/
structure FileNames extends FileExports where
  imports : Symbols := {}
  types : Surface.Frame.TypeNames := {}
  own : FileExports := {}
  published : FileExports := {}
  deriving Inhabited

namespace FileNames

def modulePrefix (mod : String) := "module_" ++ Identifier.component mod ++ "_"

def declarationSymbol (names : FileNames) (n : String) := names.own.procedures.getD n n

def symbol (names : FileNames) (n : String) :=
  (Targets.bound? n <|> names.procedures[n]? <|> names.tables[n]?).getD n

def selectTables (names : FileNames) (tables : Surface.Frame.Tables) : Surface.Frame.Tables :=
  names.tables.filterMap fun _ key => tables[key]?.map fun
    | .rows offsets => .rows (Targets.bound offsets)
    | kind => kind

/-- A template retains its provider's selections and its own private members. -/
def definition (ns : FileNames) (calls : Surface.Frame.Callables) : FileExports :=
  let methods := calls.methods.map fun _ (target,_) =>
    ns.symbol ((calls.memberTarget? target).getD target)
  let own := {ns.own with inherent := ns.inherent}.indexMethods
  {ns.toFileExports with methods,inherent := own.inherent}

def interfaces (names : FileNames) (s : Surface.Frame.Callables) (name : String) : Option Surface.Frame.Callable := do
  let method ← names.protocols[name]?.bind List.head?
  let key ← names.procedures[name ++ "_" ++ method]?
  s.shared[key]?

def calls (names : FileNames) (s : Surface.Frame.Callables) : Surface.Frame.Callables :=
  let members := names.protocols.fold (init := {}) fun (members : Surface.Frame.MemberNames) n methods =>
    match names.interfaces s n,methods.head? with
    | some c,some first => members.add (n ++ "_" ++ first) c
    | _,_ => members
  let localTypes := Std.HashMap.ofList (names.own.nominals.toList.map Prod.swap)
  let inherent? := fun receiver method => do
    if let some name := localTypes[receiver]? then
      let key := name ++ "_" ++ method
      if names.own.procedures.contains key then return key
    let methods ← names.inherent[receiver]?
    return Targets.bound (← methods[method]?)
  {s with members, inherent?, nominals := names.types}

/-- Physical frames refer to the grant by type. The worker belongs to the
    defining file, so its symbol can change when this file is imported. -/
private def initializer (calls : Surface.Frame.Callables) (site : Line) (target : String) : Except String String := do
  let [ty] ← Core.TypeExpr.applicationArgs target "..0" | site.problem "expected ..0<Type>"
  let some t@(.named n _) := calls.storageType? ty | site.problem s!"'{ty}' does not grant derive zero"
  unless calls.emptyOwners.contains n do site.problem s!"'{ty}' does not grant derive zero"
  return calls.zeroFactory t.spelling

def bindLine (calls : Surface.Frame.Callables) (site : Line) (resolve : String → Except String String) :
    Except String Line := do
  let .text words := site.content |
    return {site with content := ← Targets.mapInstruction site.content resolve}
  let words ← Targets.mapApplications words fun target => do
    let n := Targets.name target
    if n == "..0" then return ← initializer calls site target
    return (← resolve n) ++ target.drop n.length
  return {site with content := .text words}

/-- Rewrite only call operands, callback targets and the declaration
    itself. A place or a field can use the same spelling independently. -/
def linkDeclaration (names : FileNames) (calls : Surface.Frame.Callables) (d : Declaration) :
    Except String Declaration := do
  if d.words.head? == some "frame" then return d
  let privateId? := fun n => (Targets.bound? n).filter calls.privateCalls.contains
  let resolve := fun (site : Line) (n : String) => do
    if let some id := privateId? n then return id.takeWhile (· != '@')
    if let some reason := calls.missingImport? n then site.problem reason
    return names.symbol n
  let rename := fun (l : Line) => bindLine calls l (resolve l)
  if let ["import",label,"as",alias] := d.words then
    return {d with header := {d.header with content := ["import",names.imports.getD alias label]}}
  if let ["import","proc",name] := d.words then
    return {d with header := {d.header with content := ["import","proc",names.symbol name]}}
  if let "table" :: name :: _ := d.words then
    let key := names.own.tables.getD name name
    let words := d.header.words.set (d.header.words.idxOf "table" + 1) key
    let tableType? := d.tableType?.map fun
      | .rows offsets width => TableType.rows (names.own.tables.getD offsets offsets) width
      | ty => ty
    return {d with header := {d.header with content := .text words},tableType?}
  let d ← d.mapCallback (resolve d.header)
  let mut callSites := d.callSites
  unless calls.privateCalls.isEmpty do
    for h : i in [0:d.body.size] do
      let some id := (Targets.ofInstruction d.body[i].content).findSome? privateId? | continue
      callSites := callSites.push (i, (id.dropWhile (· != '@')).drop 1)
  let d := {d with callSites}
  let body ← d.body.mapM rename
  if let some p ← d.procedure? then
    let n := Targets.name p.name
    let target := names.declarationSymbol n
    if n == target then return {d with body}
    return {d.renameProcedure (target ++ p.name.drop n.length) with body, sourceName? := some (d.sourceName?.getD n)}
  return {d with header := ← rename d.header,body}

def link (names : FileNames) (unit : Module) (calls : Surface.Frame.Callables := {}) : Except String Module := do
  let declarations ← unit.declarations.mapM (names.linkDeclaration calls)
  return {unit with declarations}

end FileNames
end Vive.Source
