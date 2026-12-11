-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project
import Vive.Core.Declarations
import Vive.Compiler.Coverage
import Vive.Compiler.Inspect
import Vive.Compiler.Opt.ProbeABI
import Vive.Surface.Document

namespace Vive.Editor.Edits

open Lean (Json toJson fromJson?)
open Surface (Token)
open Surface.Frame.Logical (explicitHeader)

structure Input where
  file : String
  packages : Array PackageInput
  texts : List (String × String)
  deriving Lean.FromJson

/-- Half-open Unicode scalar offsets into the exact authored file. -/
structure Definition where
  name : String
  start : Nat
  body : Nat
  stop : Nat
  modeSite : Option Nat := none
  deriving Inhabited, Lean.ToJson

private def offset (doc : Surface.Authoring.Document) (t : Token) :=
  doc.starts[t.line-1]! + t.column-1

private def valueRange (doc : Surface.Authoring.Document) (d : Surface.Decl) : Definition :=
  let stop := offset doc d.span.2 + d.span.2.text.length
  {name := d.name.text, start := offset doc d.span.1,
   body := (d.bodySpan.map fun b => offset doc b.1).getD stop, stop}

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

abbrev Site := String × Nat × Nat

structure Value where
  fn : Surface.CheckedFunction
  domain? : Option Surface.NumericDomain
  contract : Json
  deriving Inhabited

structure Syntax where
  ranges : Std.HashMap Site Definition := {}
  values : Std.HashMap Site (Array Value) := {}
  interfaces : Array Json := #[]
  shared : Std.HashMap String Json := {}
  publicValues : Std.HashSet Site := {}
  bounds : Std.HashMap String (List Compiler.Package.WordContract) := {}

private def Syntax.addModule (x : Syntax) (file : String) (src : String)
    (m : Surface.ParsedModule) : Syntax := Id.run do
  let chars := Surface.Authoring.Document.ofString src
  let mut x := x
  for d in m.declarations do
    if d.bodySpan.isSome then
      let site := (file,d.name.line,d.name.column)
      x := {x with ranges := x.ranges.insert site (valueRange chars d)}
      if d.isPublic then x := {x with publicValues := x.publicValues.insert site}
  return x

private def Syntax.addValue (x : Syntax) (file : String) (f : Surface.CheckedFunction)
    (types : Surface.TypeEnv := {}) : Syntax :=
  let args := match f.decl.value with
    | .function fn => f.params.zipWith (fun (arg : String × Surface.Ty) (param : Surface.ParamDecl) =>
      Json.arr #[toJson arg.1,toJson param.mode.spelling,toJson arg.2.spelling]) fn.params
    | _ => #[]
  let effects := (types.signatures[f.decl.name.text]?.map (·.effects)).getD f.effects
  let domains := ((f.params.map (·.2)).push f.result).filterMap fun t =>
    (types.domain t).map fun domain => (t.spelling,toJson (domain.lower,domain.upper))
  let site := (file,f.decl.name.line,f.decl.name.column)
  let value := Json.mkObj [("params",toJson args),("result",toJson f.result.spelling),
    ("public",toJson (x.publicValues.contains site)),("effects",toJson effects),
    ("domains",Json.mkObj domains.toList)]
  let row : Value := ⟨f,types.domain f.result,value⟩
  {x with values := x.values.alter site fun vs => some ((vs.getD #[]).push row)}

structure Program where
  checked : Core.Checked
  requirements : Core.Requirements.Table
  modules : List Source.Module
  docs : Std.HashMap String Document
  paths : Array String
  authored : Syntax
  files? : Option Source.Files
  project? : Option Project

private def standalone (r : Input) : IO Program := do
  let files ← Source.load r.file r.texts
  let modules ← IO.ofExcept files.modules
  let source ← IO.ofExcept (Frontend.declarations modules)
  let (checked,requirements) ← IO.ofExcept <| Core.withRequirements source.program fun _ _ c rows => (c,rows)
  let texts := Std.HashMap.ofList files.sourceTexts
  let docs := texts.map Document.parse
  let mut x : Syntax := {}
  for (path,src) in files.texts do
    let graph ← if let some capture := files.surfaceCaptures[path]? then
      IO.ofExcept (Surface.ModuleGraph.restore capture texts)
    else if files.frames.contains path then Surface.ModuleGraph.load path (some src) texts
    else continue
    let frontend ← if graph.frames.isEmpty then some <$> IO.ofExcept (Surface.Frontend.admit graph)
      else pure (← IO.ofExcept (Source.frameGraph graph)).2.2
    let labels := Std.HashMap.ofList (graph.modules.toList.map fun u => (u.label,u.path))
    for u in graph.modules do x := x.addModule u.path u.source u.parsed
    if let some f := frontend then
      for value in f.checked.functions do x := x.addValue (labels.get! value.path) value f.checked.types
  return ⟨checked,requirements,modules,docs,files.sourcePaths,x,some files,none⟩

private def packages (r : Input) : IO Program := do
  let project ← Project.refresh {packages := r.packages} (.ofList r.texts) none
  let mut units := #[]
  let mut modules := #[]
  let mut docs := {}
  let mut paths := #[]
  let mut x : Syntax := {}
  for spec in project.packages do
    let id := spec.request.identity
    let img ← IO.ofExcept (project.images.get! id)
    units := units.push img.unit
    let some a := img.admitted | continue
    docs := docs.insertMany img.docs
    paths := paths ++ a.paths.toArray
    modules := modules ++ a.modules.toArray
    let label := fun disk => id ++ "/" ++ disk
    if let some index := a.sources.index? then
      for u in index.units do
        if let some m := u.parsed then x := x.addModule (label u.disk) u.contents m
      for f in index.functions do x := x.addValue (label f.path) f index.types
    for rule in a.sources.rules do
      if !rule.ranges.isEmpty then x := {x with bounds := x.bounds.insert rule.name rule.ranges}
    for s in spec.request.logicalModules.getD [] do
      let scope ← IO.ofExcept (a.sources.scope.module? s.name)
      for (name,member) in scope.members do
        let target := Surface.Package.memberName id s.name name
        x := {x with shared := x.shared.insert target member.api}
      let some disk := s.interface | continue
      let doc := img.docs[label disk]!
      let m ← IO.ofExcept <| Surface.parseModule disk doc.map.source .interface
      let chars := Surface.Authoring.Document.ofString doc.map.source
      for d in m.declarations do
        if d.value matches .function .. then
          let target := Surface.Package.memberName id s.name d.name.text
          x := {x with interfaces := x.interfaces.push <| Json.mkObj [
            ("file",toJson doc.path),("target",toJson target),("range",toJson (valueRange chars d))]}
  let checked ← IO.ofExcept (Compiler.Package.link units.toList)
  let rows := units.toList.flatMap (·.members)
  let requirements := Std.HashMap.ofList (rows.map fun m => (m.signature.name,m.requirements))
  return ⟨checked,requirements,modules.toList,docs,paths,x,none,some project⟩

def load (r : Input) : IO Program :=
  if r.packages.isEmpty then standalone r else packages r

def Program.evidence (input : Program) : Compiler.Coverage.Evidence :=
  match input.project? with
  | none => .standalone input.files?
  | some project =>
    let images := project.packages.toList.filterMap fun spec =>
      (project.images.get! spec.request.identity).toOption
    .package (images.map (·.unit)) (images.filterMap (·.admitted))

def coverage (dir name : String) (flags : List String) : IO UInt32 := do
  try
    let waits := flags.head? == some "--waits"
    let spec ← Project.load (dir :: (if waits then flags.drop 1 else flags)).toArray
    let input ← packages ⟨dir,spec.packages,[]⟩
    let identity := (spec.packages.back?.map (·.request.identity)).getD ""
    let owned := Compiler.Coverage.ownedByPackage identity
    let report ← if name == "--typing" && !waits then pure (Compiler.Coverage.declaredTyping input.checked)
      else if name == "--entries" && !waits then IO.ofExcept <| Compiler.Coverage.inventory input.checked owned input.evidence
      else do
        let [q] := input.checked.procs.filter (fun q => owned q && (q.decl.name == name || q.decl.sourceName == name))
          | throw (IO.userError s!"unknown or ambiguous root package member '{name}'")
        if waits then IO.ofExcept <| Compiler.Coverage.waits input.checked q.decl.name
        else IO.ofExcept <| Compiler.Coverage.report input.checked (some q.decl.name) none input.evidence
    IO.println report.compress
    return (0 : UInt32)
  catch e =>
    IO.eprintln e.toString
    return 1

def Program.declarations (input : Program) : Std.HashMap (String × Nat × String) Source.Declaration := Id.run do
  let mut sites := {}
  for m in input.modules do
    for d in m.declarations do
      let some proc := d.procedure | continue
      let name := d.sourceName?.getD (Source.Targets.name proc.name)
      sites := sites.insert (d.header.file.getD "",d.header.number,name) d
  return sites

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
