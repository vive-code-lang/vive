-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits.Program
import Vive.Compiler.Inspect.Site
import Vive.Compiler.HostCall.Typed
import Vive.JsonOutput

namespace Vive.Editor.Edits

open Lean (Json toJson fromJson?)
open Surface.Authoring (Definition)

private structure Member where
  proc : Core.CheckedProc
  source : Option Source.Declaration

private def index (input : Program) : Except String (Json × Array Member) := do
  let graph := input.checked
  let mut spans : Std.HashMap Site Definition := {}
  let mut starts : Std.HashMap String (Array Nat) := {}
  for (key,doc) in input.docs do
    let src := doc.map.source
    let chars := Surface.Authoring.Document.ofString src
    starts := starts.insert key chars.starts
    let ranges := chars.lineRanges doc.rows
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
    members := members.push ⟨q,d⟩
    rows := rows.push <| Json.mkObj [
      ("symbol",toJson p.name),("name",toJson p.sourceName),("file",toJson physical),("origin",toJson p.origin),
      ("range",toJson span),("arithmetic",toJson (d.bind (·.wordArithmetic))),
      ("calls",toJson calls.eraseDups),("public",toJson (!p.isPrivate))]
  let docs := input.docs.toList.map fun (_,d) => (d.path,toJson d.map.source)
  let report := Json.mkObj [("procedures",toJson rows),("interfaces",toJson input.authored.interfaces),
                     ("files",Json.mkObj docs),("paths",toJson input.paths)]
  return (report,members)

private def contracts (input : Program) (members : Array Member) (names : Option (Array String)) :
    Except String Json := do
  let graph := input.checked
  let effects ← Compiler.Inspect.Effects.ofChecked graph
  let procs := effects.targets.map fun _ (q : Core.CheckedProc) => q.decl
  let view : Core.Declarations.RequirementView := ⟨Analysis.Associations.table graph.methods,input.requirements,procs,graph.records,none,{}⟩
  let selected := names.map Std.HashSet.ofArray
  let mut rows := #[]
  for ⟨q,d⟩ in members do
    let p := q.decl
    if let some wanted := selected then
      unless wanted.contains p.name do continue
    let api := Core.Declarations.procedure p.sourceName p view false
    let mut facts := [
      ("public",toJson (!p.isPrivate)),("withoutRefusal",toJson (effects.withoutErr.contains p.name)),
      ("byteBankWrites",toJson (effects.byteBankWrites.getD p.name [])),
      ("readOnly",toJson (Compiler.Package.scalarPermissions graph q [] effects.scalars))] ++
      (effects.permissions q (p.params.map Core.Ty.var)).map fun (n,v) => (n,toJson v)
    if p.capabilities.used then facts := ("grants",toJson p.capabilities) :: facts
    if let some f := d.bind (·.procedure) then
      let shape := input.authored.shared.getD p.name (Compiler.Package.Promises.sourceShape f.frame)
      facts := ("logical",shape) :: facts
    rows := rows.push (p.name,(toJson api).mergeObj (Json.mkObj facts))
  return Json.mkObj [("workers",toJson rows)]

private def observe (input : Program) (name : String) (args : Array Json) : Except String Json := do
  let entry ← Compiler.HostCall.prepareTyped input.checked name Core.Checked.reachable
  let bound ← Compiler.HostCall.bindTyped entry args
  Compiler.HostCall.runTyped entry bound (positional := true)

/-- Select contracts after resolving authored names in the inventory. Reference
    checks and optional proof reports share the same admitted graph. -/
def serve (reports : Option (Program → List String → Json)) : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let reply := fun data => stdout.putStrLn (JsonOutput.document data)
  try
    let r : Input ← IO.ofExcept ((JsonInput.parse (← stdin.getLine)).bind fromJson?)
    let input ← load r
    let (inventory,members) ← IO.ofExcept (index input)
    reply inventory
    stdout.flush
    let projection ← stdin.getLine
    if projection.isEmpty then return (0 : UInt32)
    let names ← IO.ofExcept ((JsonInput.parse projection).bind fromJson?)
    reply (← IO.ofExcept (contracts input members names))
    stdout.flush
    let selection ← stdin.getLine
    unless selection.isEmpty do
      let query ← IO.ofExcept (JsonInput.parse selection)
      let names ← IO.ofExcept (query.getObjValAs? (List String) "proofs")
      let checks ← IO.ofExcept (query.getObjValAs? (List (String × Array Json)) "checks")
      let proofs := reports.elim Json.null fun report => report input names
      let observations := checks.map fun (name,args) =>
        match observe input name args with
        | .ok value => value
        | .error e => Json.mkObj [("error",toJson e)]
      reply (Json.mkObj [("proofs",proofs),("checks",toJson observations)])
    return 0
  catch e =>
    let p := Problem.read e.toString
    let code := (p.code.filter (· != "S_CORE_REJECTED")).getD "E_ADMISSION"
    let diagnostic := (Surface.CoreRejection.read? e.toString <|> Surface.Driver.diagnostic? e.toString).getD <|
      Json.mkObj <| (if p.file.isEmpty then [] else [("source",toJson p.file)]) ++
        (if p.line == 0 then [] else [("line",toJson p.line)]) ++
        (p.column.toList.map fun c => ("column",toJson c)) ++
        [("code",toJson code),("message",toJson p.message)] ++
        (if code == Core.IR.FrameOrigin.code then Surface.CoreRejection.frameContext p.related else [])
    reply (Json.mkObj [("diagnostic",diagnostic)])
    return 2

end Vive.Editor.Edits
