-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Edits.Program
import Vive.Compiler.Coverage
import Vive.Compiler.Inspect
import Vive.Compiler.Opt.ProbeABI

namespace Vive.Editor.Edits

open Lean (Json toJson fromJson?)
open Surface (Token)
open Surface.Frame.Logical (explicitHeader)

private def declarationHead (tokens : Array Token) (start : Nat) : Option (Token × Token × Token) := do
  let row := explicitHeader (tokens.extract start (start+3))
  let first ← row[0]?
  let i := if ["pub","private","policy"].contains first.text then 1 else 0
  return (first,← row[i]?,← row[i+1]?)

/-- For a braced frame the lexer knows which delimiters belong to code.
    Keep visibility modifiers, which precede the physical header's site. -/
private def frameRanges (doc : Document) (chars : Surface.Authoring.Document) :
    Std.HashMap (Nat × Nat) Definition := Id.run do
  let tokens := doc.rows.flatten
  let mut start := 0
  let mut depth := 0
  let mut body := none
  let mut ranges := {}
  for (t,i) in tokens.zipIdx do
    if depth == 0 && (t.text == "{" || (body.isNone && t.text == "=")) then body := some t
    if t.text == "{" then depth := depth + 1
    if t.text == "}" then depth := depth - 1
    unless depth == 0 && (t.text == "}" || t.text == ";") do continue
    if let (some (first,tag,name),some block) := (declarationHead tokens start,body) then
      if ["fn","proc"].contains tag.text then
        ranges := ranges.insert tag.toSite.key {
          name := name.text, start := offset chars first, body := offset chars block,
          stop := offset chars t + 1 }
    start := i+1
    body := none
  return ranges

private def lineRanges (doc : Document) (chars : Surface.Authoring.Document) :
    Std.HashMap (Nat × Nat) Definition := Id.run do
  let lines := (chars.text.splitOn "\n").toArray
  let last := fun i => chars.starts[i]! + (lines[i]!.dropRightWhile (· == '\r')).length
  let mut ranges := {}
  for (row,i) in doc.rows.zipIdx do
    let some (t,head,name) := declarationHead row 0 | continue
    if t.column != 1 then continue
    unless ["fn","proc","implements"].contains head.text do continue
    let mut body := chars.starts[i+1]?.getD (last i)
    let mut stop := last i
    if head.text == "fn" then
      if let some eq := row.find? (·.text == "=") then body := offset chars eq
      else
        for j in [i+1:lines.size] do
          let line := lines[j]!
          if line.trim.isEmpty || line.front == '#' then continue
          if !line.front.isWhitespace then break
          stop := last j
    else
      for j in [i+1:lines.size] do
        if Source.tokens lines[j]! == ["end"] then
          stop := last j
          break
    if stop ≥ body then
      ranges := ranges.insert (i+1,1) {name := name.text,start := chars.starts[i]!,body,stop}
  return ranges

def Program.evidence (input : Program) : Compiler.Coverage.Evidence :=
  match input.project? with
  | none => .standalone input.files?
  | some project =>
    let images := project.packages.toList.filterMap fun spec =>
      (project.images.get! spec.request.identity).toOption
    .package (images.map (·.unit)) (images.filterMap (·.admitted))

private def index (input : Program) : Except String Json := do
  let graph := input.checked
  let mut spans := input.authored.ranges
  let mut starts : Std.HashMap String (Array Nat) := {}
  for (key,doc) in input.docs do
    let src := doc.map.source
    let chars := Surface.Authoring.Document.ofString src
    starts := starts.insert key chars.starts
    let ranges := if Source.isSurface src || Surface.Frame.explicitModule src then frameRanges doc chars
                  else lineRanges doc chars
    for ((line,column),span) in ranges do spans := spans.insert (key,line,column) span
  let sites := input.declarations
  let procs := graph.proceduresByName.map fun _ (q : Core.CheckedProc) => q.decl
  let view : Core.Declarations.RequirementView := ⟨graph.methods,input.requirements,procs,graph.records,none⟩
  let effects ← Compiler.Inspect.Effects.ofChecked graph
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
    if let some choice := graph.methods.lookup p.name then
      calls := calls ++ choice.implementations
    if let some target := graph.residentEdits.lookup p.name then calls := target.target :: calls
    let api := Core.Declarations.procedure p.sourceName p view false
    let mut facts := [
      ("public",toJson (!p.isPrivate)),("withoutRefusal",toJson (effects.withoutErr.contains p.name)),
      ("byteBankWrites",toJson (effects.byteBankWrites.getD p.name [])),
      ("readOnly",toJson (Compiler.Package.scalarPermissions graph q))] ++
      (effects.permissions q (p.params.map Core.Ty.var)).map fun (n,v) => (n,toJson v)
    if p.capabilities.used then facts := ("grants",toJson p.capabilities) :: facts
    if let some f := d.bind (·.procedure) then
      if let some logical := f.frame.logical then facts := ("logical",toJson logical) :: facts
    if let some ranges := input.authored.bounds[p.name]? then facts := ("ranges",toJson ranges) :: facts
    if let some declared := input.authored.shared[p.name]? then
      facts := ("value",declared) :: facts
    else if let some values := input.authored.values[site]? then
      facts := ("value",if values.size == 1 then values[0]!.contract else toJson (values.map (·.contract))) :: facts
    rows := rows.push <| Json.mkObj [
      ("symbol",toJson p.name),("name",toJson p.sourceName),("file",toJson physical),("origin",toJson p.origin),
      ("range",toJson span),("arithmetic",toJson (d.bind (·.wordArithmetic))),
      ("calls",toJson calls.eraseDups),("contract",(toJson api).mergeObj (Json.mkObj facts))]
  let docs := input.docs.toList.map fun (_,d) => (d.path,toJson d.map.source)
  return Json.mkObj [("procedures",toJson rows),("interfaces",toJson input.authored.interfaces),
                     ("files",Json.mkObj docs),("paths",toJson input.paths)]

private def observe (input : Program) (name : String) (args : List String) : Except String Json := do
  let abi ← Compiler.Opt.ProbeABI.prepare input.checked {root := name, inputs := args}
  let words := abi.arguments.toArray.map fun a => match a.input with
    | .word n => some n | _ => none
  let bounds := input.authored.bounds.getD name []
  if bounds.any (fun r => r.when == "entry" && !r.accepts words) then return abi.refused
  abi.reference input.checked name

def run : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  try
    let r : Input ← IO.ofExcept ((Json.parse (← stdin.getLine)).bind fromJson?)
    let input ← load r
    stdout.putStrLn (← IO.ofExcept (index input)).compress
    stdout.flush
    -- Certify only the selected roots, on the same graph that passed admission.
    let selection ← stdin.getLine
    unless selection.isEmpty do
      let query ← IO.ofExcept (Json.parse selection)
      let names ← IO.ofExcept (query.getObjValAs? (List String) "proofs")
      let checks ← IO.ofExcept (query.getObjValAs? (List (String × List String)) "checks")
      let evidence := input.evidence
      let reports := names.map fun name =>
        match Compiler.Coverage.report input.checked (some name) none evidence with
        | .ok report => (name,toJson report)
        | .error message => (name,Json.mkObj [("unavailable",toJson message)])
      let observations := checks.map fun (name,args) =>
        match observe input name args with
        | .ok value => value
        | .error e => Json.mkObj [("error",toJson e)]
      stdout.putStrLn (Json.mkObj [("proofs",Json.mkObj reports),("checks",toJson observations)]).compress
    return 0
  catch e =>
    let p := Problem.read e.toString
    let diagnostic := (Surface.Driver.diagnostic? e.toString).getD <| Json.mkObj [
      ("source",toJson p.file),("line",toJson p.line),("column",toJson p.column),
      ("code","E_ADMISSION"),("message",toJson p.message)]
    stdout.putStrLn (Json.mkObj [("diagnostic",diagnostic)]).compress
    return 2

end Vive.Editor.Edits
