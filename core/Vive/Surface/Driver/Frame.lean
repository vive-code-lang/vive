-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Module
import Vive.Surface.Program
import Vive.Surface.Driver.Native
import Vive.Surface.Driver.Fingerprint
import Vive.Surface.Driver.Origins
import Vive.Compiler.Opt.ProbeABI
import Vive.Source.Signature.Render
import Vive.Source.Targets

namespace Vive.Surface.Driver.FrameRequest
open Lean _root_.System

structure Input where
  name : String
  root : Source.Module
  files : Source.Files
  checked : Core.Checked
  physical : Thunk Source.Module

/-- Capture physical file imports through the same loader as Core and package clients. -/
def capture (path : FilePath) (text : String) (r : Json) : IO Source.Files := do
  let entry ← ModuleGraph.overlayPath ((← IO.currentDir) / path)
  let dir := entry.parent.getD "."
  let mut supplied := [(entry.toString,text)]
  if let some obj := field? r "files" then
    for (name,value) in (← IO.ofExcept obj.getObj?).fold (fun xs k v => (k,v)::xs) [] do
      let actual ← ModuleGraph.overlayPath (dir / name)
      unless actual == entry do supplied := (actual.toString, ← IO.ofExcept value.getStr?) :: supplied
  Source.load entry supplied

def parse (path : FilePath) (text : String) (r : Json) : IO Json := do
  let files ← capture path text r
  let (origin,source) :: _ := files.texts | throw (IO.userError "missing frame module")
  let m ← IO.ofExcept (files.moduleAt origin source)
  let name ← IO.ofExcept (Frame.moduleName path.toString text)
  return json [("profile","frame"),("module",name),("declarations",.arr <| m.declarations.map fun d =>
    json [("words",toJson d.header.words),("body",toJson (d.body.map (·.words)))])]

/-- The physical reader has no logical argument modes for inferring loans.
    Use the admitted generic declarations before specialization. -/
private def physicalModule (root : Source.Module) (procs : List Core.Proc) : Source.Module :=
  let args := Std.HashMap.ofList (procs.map fun p => (p.name,p.args))
  let declarations := root.declarations.map fun d => Id.run do
    let some p := d.procedure | return d
    if p.frame.logical.isNone then return d
    let some slots := args[Source.Targets.name p.name]? | return d
    let inferred := inferredLoanTypes p.frame slots
    if inferred.isEmpty then return d
    let spellings := Std.HashMap.ofList (inferred.map fun (f,t) =>
      (f.render, ({f with type := some t} : Source.Formal).render))
    let words := d.header.words.map fun word => spellings.getD word word
    return {d with header := {d.header with content := .text words}}
  {root with declarations}

private def load (path : FilePath) (text : String) (r : Json) : IO Input := do
  let files ← capture path text r
  let modules ← IO.ofExcept files.modules
  let program := (← IO.ofExcept (Frontend.declarations modules)).program
  let checked ← IO.ofExcept (Core.check program)
  let some root := modules.head? | throw (IO.userError "missing frame module")
  return ⟨← IO.ofExcept (Frame.moduleName path.toString text),root,files,checked,
    Thunk.mk (fun _ => physicalModule root program.procs)⟩

private def entryDecl (i : Input) (name : String) : Except String Source.Declaration := do
  let some d := i.root.declarations.find? (·.procedure.any (·.name == name)) |
    failAt (i.root.file.getD "<source>") (Site.atPosition 1 1) "S_ENTRY" s!"unknown frame entry {name}"
  if d.isPrivate then
    failAt (i.root.file.getD "<source>") (Site.atPosition d.header.number d.header.column) "S_VISIBILITY" s!"private procedure {name} is not a host entry"
  return d

private def api (i : Input) (name : Option String) : Except String Json := do
  let ds ← match name with
    | some n => pure #[← entryDecl i n]
    | none => pure (i.root.declarations.filter fun d => !d.isPrivate && d.procedure.isSome)
  let contract := json [("profile","frame"),("module",i.name),
    ("functions",.arr (ds.map fun d => json [("name",d.procedure.get!.name),("frame",toJson d.frameWords)]))]
  return contract.setObjVal! "fingerprint" (toJson (apiFingerprint contract))

private def emitted (p : Export.Product) := json [
  ("core",p.text),("core_entry",p.entry),("mappings",.arr p.mapping)]

private def inputText (val : Json) : String := val.getStr?.toOption.getD val.compress

private def forward (target : Source.Declaration) (alias : String) : Source.Declaration :=
  let proc := target.procedure.get!
  { header := {target.header with content := ["proc", alias] ++ target.frameWords}
    body := #[{target.header with content := ["tail", proc.name]}]
    procedure := some {proc with name := alias} }

/-- Aliases use an ordinary tail call with the exact source frame. For a
    relocated output, imports continue to resolve to the same physical files. -/
private def product (i : Input) (out : FilePath) (name : String) (alias : Option String)
    (bound : Option (Array UInt64) := none) : Except String Export.Product := do
  let i := {i with root := i.physical.get}
  let root ← entryDecl i name
  let alias := alias.getD name
  if alias != name && i.root.declarations.any (·.procedure.any (·.name == alias)) then
    failAt (i.root.file.getD "<source>") (Site.atPosition root.header.number 1) "S_DUPLICATE" s!"export name {alias} is already in the module"
  let original := FilePath.mk (i.root.file.getD "")
  if let some args := bound then
    let hasMain := i.root.declarations.any (·.procedure.any (·.name == "main"))
    let mut inner := "_frame_main"
    while i.root.declarations.any (·.procedure.any (·.name == inner)) do inner := inner ++ "_"
    let target := if name == "main" then inner else name
    let mut ds := #[]
    for d in i.root.declarations do
      let rewrite := fun (ln : Source.Line) => do
        let content ← Source.Targets.mapInstruction ln.content fun n => pure (if n == "main" then inner else n)
        pure {ln with content}
      let mut d := d
      if hasMain then
        d := {d with body := ← d.body.mapM rewrite, header := ← rewrite d.header}
        if d.procedure.any (·.name == "main") then
          d := d.renameProcedure inner
      if let ["import",dep] := d.header.words then
        if dep.endsWith ".vive" || dep.contains '/' then d := {d with header := {d.header with content := ["import",Program.relativeImport (original.parent.getD "." / dep) out]}}
      ds := ds.push d
    return Export.render "main" (ds.push (← Export.wordMain target root args))
  let mut ds := i.root.declarations.map fun d =>
    match d.header.words with
    | ["import",dep] => if !(dep.endsWith ".vive" || dep.contains '/') then d else {d with header := {d.header with content := ["import",Program.relativeImport (original.parent.getD "." / dep) out]}}
    | _ => d
  if alias != name then
    ds := ds.push (forward root alias)
  return Export.render alias ds

/-- Physical file imports share the same captured paths as recursive Core loading. -/
private def graph (i : Input) : IO Json := do
  let root := _root_.System.FilePath.mk i.root.file.get!
  let dir := root.parent.getD "."
  let mut files := #[]
  let texts := Std.HashMap.ofList i.files.sourceTexts
  let mut links := #[(root.fileName.getD "",root.toString)]
  for (path,_) in i.files.texts do
    if let some m := i.files.declaredModule? path then
      for d in m.declarations do
        if let ["import",dep] := d.words then
          if dep.endsWith ".vive" || dep.contains '/' then
            let logical := (FilePath.mk path).parent.getD "." / dep
            let target ← ModuleGraph.overlayPath logical
            links := links.push (Program.relativeImport logical dir,target.toString)
  for (path,text) in i.files.sourceTexts do
    if !links.any (fun (_,p) => p == path) then links := links.push (Program.relativeImport path dir,path)
  for (logical,physical) in links do
    files := files.push (json [("logical",logical),("path",physical),("source",texts.get! physical)])
  let functions := i.root.declarations.filterMap fun d => d.procedure.map fun p =>
    json [("name",json [("text",p.name),("line",toJson d.header.number),("column",toJson d.header.column)]),
          ("public",toJson (!d.isPrivate)),("body",.null)]
  let outline := json [("module",i.name),("functions",.arr functions),("imports",toJson i.root.imports)]
  return json [("root",outline),("files",.arr files),("limits",json []),
               ("capture",toJson (⟨root.fileName.getD "",links⟩ : ModuleCapture))]

private def directory (r : Json) : IO FilePath := do
  ModuleGraph.overlayPath ((← IO.currentDir) / (string? r "outputDir").getD ".")

def handle (path : String) (text : String) (op : String) (r : Json) : IO Json := do
  let i ← load path text r
  let entry := (string? r "entry").getD "main"
  let args := (r.getObjValAs? (Array Json) "inputs").toOption.getD #[]
  match op with
  | "authoring-graph" => graph i
  | "export-group" =>
    let entries ← IO.ofExcept <| r.getObjValAs? (Array String) "entries"
    let bundled := (r.getObjValAs? Bool "bundle").toOption.getD false
    let out ← directory r
    let rows ← entries.mapIdxM fun idx n => do
      let alias := if bundled then some s!"bundle_entry_{idx}" else none
      let p ← IO.ofExcept <| if let some target := alias then do
        let d ← entryDecl {i with root := i.physical.get} n
        let relative := if (field? r "outputDir").isSome then Program.relativeImport (FilePath.mk i.root.file.get!) out else i.root.file.get!
        let dep : Source.Declaration := {header := {d.header with content := ["import",relative]}}
        if i.root.declarations.any (·.procedure.any (·.name == target)) then
          failAt path (Site.atPosition d.header.number 1) "S_DUPLICATE" s!"bundle symbol {target} already exists"
        pure (Export.render target #[dep,forward d target])
      else product i out n none
      return (emitted p).mergeObj (json [("entry",n),("api",← IO.ofExcept (api i (some n)))])
    return json [("entries",.arr rows),("bindings",json []),("profile","frame"),("core_admission","checked")]
  | "check" => return json [("status","checked"),("profile","frame"),("core_admission","checked"),
      ("functions",toJson (i.root.declarations.filter (·.procedure.isSome)).size)]
  | "api" | "inspect" => IO.ofExcept (api i (string? r "entry"))
  | "run" =>
    discard <| IO.ofExcept <| entryDecl i entry
    let abi ← IO.ofExcept <| Compiler.Opt.ProbeABI.prepare i.checked {root := entry,inputs := args.toList.map inputText}
    let result ← IO.ofExcept <| abi.reference i.checked entry
    return json [("observation",result.setObjVal! "value" ((field? result "result").getD .null))]
  | "emit-core-export" | "emit-core-unit" =>
    return emitted (← IO.ofExcept <| product i (← directory r) entry (string? r "exportName"))
  | "emit-core" | "build" =>
    let words ← IO.ofExcept <| args.mapM fun a => Core.Reference.parseWordInput (inputText a)
    if op == "emit-core" then return emitted (← IO.ofExcept <| product i (← directory r) entry none (some words))
    return ← IO.FS.withTempDir fun tmp => do
      let p ← IO.ofExcept <| product i tmp entry none (some words)
      let out ← buildCoreIn tmp p.text (← stringField r "output") ((string? r "opt").getD "2")
      return (emitted p).setObjVal! "observation" out
  | _ => throw <| IO.userError s!"{path}:1:1: S_UNSUPPORTED: {op} does not apply to a frame module"

end Vive.Surface.Driver.FrameRequest
