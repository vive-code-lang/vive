-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project
import Vive.Core.Declarations
import Vive.Surface.Document

/-! Capture declarations, source ranges and the admitted graph for completions and edits. -/
namespace Vive.Editor.Edits

open Lean (Json toJson fromJson?)
open Surface (Token)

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

def offset (doc : Surface.Authoring.Document) (t : Token) :=
  doc.starts[t.line-1]! + t.column-1

private def valueRange (doc : Surface.Authoring.Document) (d : Surface.Decl) : Definition :=
  let stop := offset doc d.span.2 + d.span.2.text.length
  {name := d.name.text, start := offset doc d.span.1,
   body := (d.bodySpan.map fun b => offset doc b.1).getD stop, stop}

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

def Program.declarations (input : Program) : Std.HashMap (String × Nat × String) Source.Declaration := Id.run do
  let mut sites := {}
  for m in input.modules do
    for d in m.declarations do
      let some proc := d.procedure | continue
      let name := d.sourceName?.getD (Source.Targets.name proc.name)
      sites := sites.insert (d.header.file.getD "",d.header.number,name) d
  return sites

end Vive.Editor.Edits
