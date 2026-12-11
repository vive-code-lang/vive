-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project.Linked
import Vive.Core.Declarations
import Vive.Surface.Authoring.Definition

/-! Capture declarations, source ranges and the admitted graph for completions and edits. -/
namespace Vive.Editor.Edits

open Lean (Json toJson fromJson?)
open Surface.Authoring (Definition)

structure Input where
  file : String
  packages : Array PackageInput
  texts : List (String × String)
  deriving Lean.FromJson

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
      x := {x with ranges := x.ranges.insert site (chars.valueRange d)}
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

inductive Admission where
  | file (checked : Core.Checked) (files : Source.Files)
  | project (linked : Project.Linked)

/-- Ordinary admission is enough to check a completed draft. -/
structure Snapshot where
  admission : Admission
  requirements : Core.Requirements.Table
  modules : List Source.Module
  paths : Array String

structure Program extends Snapshot where
  docs : Std.HashMap String Document
  authored : Syntax

def Program.checked (p : Program) : Core.Checked :=
  match p.admission with
  | .file checked _ => checked
  | .project linked => linked.checked

def Program.project? (p : Program) : Option Project :=
  match p.admission with
  | .project linked => some linked.project
  | .file .. => none

def ofFile (file : String) (overlay : Source.Texts) (providers : List System.FilePath := []) : IO Snapshot := do
  let (files,_) ← Source.loadEntry file overlay none providers
  let modules ← IO.ofExcept files.modules
  let source ← IO.ofExcept (Frontend.declarations modules)
  let (checked,requirements) ← IO.ofExcept <| Core.withRequirements source.program fun _ _ c rows => (c,rows)
  return ⟨.file checked files,requirements,modules,files.sourcePaths⟩

private def Syntax.ofFile (files : Source.Files) (texts : Std.HashMap String String) : IO Syntax := do
  let mut x : Syntax := {}
  for (path,src) in files.texts do
    let graph ← if let some capture := files.surfaceCaptures[path]? then
      IO.ofExcept (Surface.ModuleGraph.restore capture texts)
    else if files.frames.contains path then Surface.ModuleGraph.load path (some src) texts
    else continue
    let frontend ← if graph.frames.isEmpty then some <$> IO.ofExcept (files.admitValues graph)
      else pure (← IO.ofExcept (files.admitFrame graph)).2.2
    let labels := Std.HashMap.ofList (graph.modules.toList.map fun u => (u.label,u.path))
    for u in graph.modules do x := x.addModule u.path u.source u.parsed
    if let some f := frontend then
      for value in f.checked.functions do x := x.addValue (labels.get! value.path) value f.checked.types
  return x

def ofProject (project : Project) : IO Snapshot := do
  let linked ← IO.ofExcept project.link
  let admitted := linked.images.filterMap (·.2.admitted)
  let rows := linked.images.flatMap (·.2.unit.members)
  let requirements := Std.HashMap.ofList (rows.map fun m => (m.signature.name,m.requirements))
  return ⟨.project linked,requirements,admitted.flatMap (·.modules),(admitted.flatMap (·.paths)).toArray⟩

private def Syntax.ofProject (linked : Project.Linked) : IO Syntax := do
  let mut x : Syntax := {}
  for (spec,img) in linked.images do
    let id := spec.request.identity
    let some a := img.admitted | continue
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
            ("file",toJson doc.path),("target",toJson target),("range",toJson (chars.valueRange d))]}
  return x

def Snapshot.documentKey? (s : Snapshot) (path : String) : Option String :=
  match s.admission with
  | .file _ files => (files.sourceTexts.find? (·.1 == path)).map Prod.fst
  | .project linked => linked.images.findSome? fun (_,img) =>
    (img.docs.toList.find? (·.2.path == path)).map Prod.fst

/-- Recover editable body ranges and value contracts from the admitted sources. -/
def Snapshot.program (s : Snapshot) : IO Program := do
  match s.admission with
  | .file _ files =>
    let texts := Std.HashMap.ofList files.sourceTexts
    return ⟨s,texts.map Document.parse,← Syntax.ofFile files texts⟩
  | .project linked => return ⟨s,linked.documents,← Syntax.ofProject linked⟩

def load (r : Input) : IO Program := do
  let s ← if r.packages.isEmpty then ofFile r.file r.texts
    else ofProject (← Project.refresh {packages := r.packages} (.ofList r.texts) none)
  s.program

def Program.declarations (input : Program) : Std.HashMap (String × Nat × String) Source.Declaration := Id.run do
  let mut sites := {}
  for m in input.modules do
    for d in m.declarations do
      let some proc := d.procedure | continue
      let name := d.sourceName?.getD (Source.Targets.name proc.name)
      sites := sites.insert (d.header.file.getD "",d.header.number,name) d
  return sites

end Vive.Editor.Edits
