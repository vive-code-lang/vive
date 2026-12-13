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
  types : Surface.TypeEnv
  isPublic : Bool
  deriving Inhabited

def Value.domain? (v : Value) : Option Surface.NumericDomain :=
  v.types.domain v.fn.result

structure Syntax where
  names? : Option Surface.Driver.ValueNames := none
  ranges : Std.HashMap Site Definition := {}
  values : Std.HashMap Site (Array Value) := {}
  interfaces : Array Json := #[]
  shared : Std.HashMap String Json := {}
  publicValues : Std.HashSet Site := {}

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
  | .file checked .. => checked
  | .project linked => linked.checked

def Program.project? (p : Program) : Option Project :=
  match p.admission with
  | .project linked => some linked.project
  | .file .. => none

def ofFile (file : String) (overlay : Source.Texts) (providers : List System.FilePath := []) : IO Snapshot := do
  let files ← Source.loadEntry file overlay providers
  let modules ← IO.ofExcept files.modules
  let source ← IO.ofExcept (Frontend.declarations modules)
  let (checked,requirements) ← IO.ofExcept <| Core.withRequirements source.program fun _ _ c rows => (c,rows)
  return ⟨.file checked files,requirements,modules,files.sourcePaths⟩

def ofProject (project : Project) : IO Snapshot := do
  let linked ← IO.ofExcept project.link
  let admitted := linked.images.filterMap (·.2.admitted)
  let rows := linked.images.flatMap (·.2.unit.members)
  let requirements := Compiler.Package.Member.requirementsByName rows
  return ⟨.project linked,requirements,admitted.flatMap (·.modules),(admitted.flatMap (·.paths)).toArray⟩

private def Syntax.ofProject (linked : Project.Linked) : Syntax := Id.run do
  let mut x : Syntax := {}
  for (spec,img) in linked.images do
    let some a := img.admitted | continue
    for m in spec.request.logicalModules.getD [] do
      let some disk := m.interface | continue
      let key := Project.documentKey spec.request disk
      let doc := img.docs[key]!
      let chars := Surface.Authoring.Document.ofString doc.map.source
      let some source := a.sources.direct[key]? | continue
      for (line,h) in source.headers do
        let some p := h.declaration.procedure | continue
        let name := Source.Targets.name p.name
        let symbol := Surface.Package.memberName spec.request.identity m.name name
        let start := chars.starts[line-1]!
        let stop := start + (doc.row line).back?.elim 0 (fun t => t.column - 1 + t.text.length)
        let span : Definition := {name,start,body := stop,stop}
        x := {x with shared := x.shared.insert symbol (Compiler.Package.Promises.sourceShape p.frame)}
        x := {x with interfaces := x.interfaces.push <| Json.mkObj [
          ("file",toJson doc.path),("target",toJson symbol),("range",toJson span)]}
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
    return ⟨s,texts.map Document.parse,{}⟩
  | .project linked => return ⟨s,linked.documents,Syntax.ofProject linked⟩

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
