-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits.Program
import Vive.Compiler.Inspect.Site
import Vive.Compiler.HostCall

namespace Vive.Editor.Edits

open Lean (Json toJson fromJson?)
open Surface.Authoring (Definition)

private structure Member where
  proc : Core.CheckedProc
  source : Option Source.Declaration
  site : Site

private def index (input : Program) : Except String (Json × Array Member) := do
  let graph := input.checked
  let mut spans := input.authored.ranges
  let mut starts : Std.HashMap String (Array Nat) := {}
  for (key,doc) in input.docs do
    let src := doc.map.source
    let chars := Surface.Authoring.Document.ofString src
    starts := starts.insert key chars.starts
    let ranges := if Surface.Preamble.present src then chars.frameRanges doc.rows
                  else chars.lineRanges doc.rows
    for ((line,column),span) in ranges do spans := spans.insert (key,line,column) span
  let sites := input.declarations
  let methods := Analysis.Associations.ofList graph.methods
  let mut members := #[]
  let mut rows := #[]
  for q in graph.procs do
    let p := q.decl
    let (file,line) := (Core.sourceLine? p.location).getD (p.origin,0)
    let d := sites[(file,line,p.sourceName)]?
    let site := (file,line,(d.map (·.header.column)).getD 0)
    let physical := (input.docs[file]?.map (·.path)).getD file
    let span : Option Definition := do
      let d ← d
      let range ← spans[site]?
      let modeSite := if d.wordArithmetic.isNone || d.arithmeticColumn == 0 then none else some (starts[file]![line-1]! + d.arithmeticColumn-1)
      return {range with modeSite}
    let mut calls := (← q.callSites).map Prod.fst
    if let some choice := methods.lookup p.name then
      calls := calls ++ choice.implementations
    if let some target := graph.residentEdits.lookup p.name then calls := target.target :: calls
    members := members.push ⟨q,d,site⟩
    rows := rows.push <| Json.mkObj [
      ("symbol",toJson p.name),("name",toJson p.sourceName),("file",toJson physical),("origin",toJson p.origin),
      ("range",toJson span),("arithmetic",toJson (d.bind (·.wordArithmetic))),
      ("calls",toJson calls.eraseDups),("public",toJson (!p.isPrivate))]
  let docs := input.docs.toList.map fun (_,d) => (d.path,toJson d.map.source)
  let report := Json.mkObj [("procedures",toJson rows),("interfaces",toJson input.authored.interfaces),
                     ("files",Json.mkObj docs),("paths",toJson input.paths)]
  return (report,members)

private def Value.contract (v : Value) : Json :=
  let f := v.fn
  let types := v.types
  let args := match f.decl.value with
    | .function fn => f.params.zipWith (fun (arg : String × Surface.Ty) (param : Surface.ParamDecl) =>
      Json.arr #[toJson arg.1,toJson param.mode.spelling,toJson arg.2.spelling]) fn.params
    | _ => #[]
  let effects := (types.signatures[f.decl.name.text]?.map (·.effects)).getD f.effects
  let domains := ((f.params.map (·.2)).push f.result).filterMap fun t =>
    (types.domain t).map fun domain => (t.spelling,toJson (domain.lower,domain.upper))
  Json.mkObj [("params",toJson args),("result",toJson f.result.spelling),
    ("public",toJson v.isPublic),("effects",toJson effects),
    ("domains",Json.mkObj domains.toList)]

private def contracts (input : Program) (members : Array Member) (names : Option (Array String)) :
    Except String Json := do
  let graph := input.checked
  let byName := graph.proceduresByName
  let scalars : Core.ScalarInputs.Reader graph := {context := ⟨.indexed graph (Thunk.pure byName),rfl⟩}
  let procs := byName.map fun _ (q : Core.CheckedProc) => q.decl
  let view : Core.Declarations.RequirementView := ⟨.ofList graph.methods,input.requirements,procs,graph.records,none⟩
  let effects ← Compiler.Inspect.Effects.ofChecked graph
  let selected := names.map Std.HashSet.ofArray
  let mut instances : Std.HashMap Site (Array String) := {}
  let mut rows := #[]
  for ⟨q,d,site⟩ in members do
    let p := q.decl
    if let some wanted := selected then
      unless wanted.contains p.name do continue
    let api := Core.Declarations.procedure p.sourceName p view false
    let mut facts := [
      ("public",toJson (!p.isPrivate)),("withoutRefusal",toJson (effects.withoutErr.contains p.name)),
      ("byteBankWrites",toJson (effects.byteBankWrites.getD p.name [])),
      ("readOnly",toJson (Compiler.Package.scalarPermissions graph q [] scalars))] ++
      (effects.permissions q (p.params.map Core.Ty.var)).map fun (n,v) => (n,toJson v)
    if p.capabilities.used then facts := ("grants",toJson p.capabilities) :: facts
    if let some f := d.bind (·.procedure) then
      if let some shape := Compiler.Package.Promises.logicalShape? f.frame then
        facts := ("logical",shape) :: facts
    if let some ranges := input.authored.bounds[p.name]? then facts := ("ranges",toJson ranges) :: facts
    if let some declared := input.authored.shared[p.name]? then
      facts := ("value",declared) :: facts
    else if let some values := input.authored.values[site]? then
      if values.size == 1 then facts := ("value",values[0]!.contract) :: facts
      else instances := instances.alter site fun names => some ((names.getD #[]).push p.name)
    rows := rows.push (p.name,(toJson api).mergeObj (Json.mkObj facts))
  -- Each worker at a template site shares the ordered list of demanded instances.
  let groups := instances.toList.map fun (site,symbols) =>
    (symbols,input.authored.values[site]!.map Value.contract)
  return Json.mkObj [("workers",toJson rows),("instances",toJson groups)]

private def observe (input : Program) (name : String) (args : List String) : Except String Json := do
  let abi ← Compiler.HostCall.prepare input.checked name args
  let words := abi.arguments.toArray.map (·.word?)
  let bounds := input.authored.bounds.getD name []
  if bounds.any (fun r => r.when == "entry" && !r.accepts words) then return abi.refused
  abi.reference input.checked name

/-- Select contracts after resolving authored names in the inventory. Reference
    checks and optional proof reports share the same admitted graph. -/
def serve (reports : Option (Program → List String → Json)) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  try
    let r : Input ← IO.ofExcept ((Json.parse (← stdin.getLine)).bind fromJson?)
    let input ← load r
    let (inventory,members) ← IO.ofExcept (index input)
    stdout.putStrLn inventory.compress
    stdout.flush
    let projection ← stdin.getLine
    if projection.isEmpty then return (0 : UInt32)
    let names ← IO.ofExcept ((Json.parse projection).bind fromJson?)
    stdout.putStrLn (← IO.ofExcept (contracts input members names)).compress
    stdout.flush
    let selection ← stdin.getLine
    unless selection.isEmpty do
      let query ← IO.ofExcept (Json.parse selection)
      let names ← IO.ofExcept (query.getObjValAs? (List String) "proofs")
      let checks ← IO.ofExcept (query.getObjValAs? (List (String × List String)) "checks")
      let proofs := reports.elim Json.null fun report => report input names
      let observations := checks.map fun (name,args) =>
        match observe input name args with
        | .ok value => value
        | .error e => Json.mkObj [("error",toJson e)]
      stdout.putStrLn (Json.mkObj [("proofs",proofs),("checks",toJson observations)]).compress
    return 0
  catch e =>
    let p := Problem.read e.toString
    let diagnostic := (Surface.Driver.diagnostic? e.toString).getD <| Json.mkObj [
      ("source",toJson p.file),("line",toJson p.line),("column",toJson p.column),
      ("code","E_ADMISSION"),("message",toJson p.message)]
    stdout.putStrLn (Json.mkObj [("diagnostic",diagnostic)]).compress
    return 2

end Vive.Editor.Edits
