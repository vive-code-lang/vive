-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project
import Vive.Compiler.Inspect
import Vive.Core.Declarations

namespace Vive.Editor

open Compiler.Inspect

private def link (project : Project) : Core.Result (Core.Checked × Std.HashMap String Document) := do
  let images ← project.packages.toList.mapM fun spec => project.images.get! spec.request.identity
  let docs := images.foldl (fun docs img => docs.insertMany img.docs) ({} : Std.HashMap String Document)
  return (← Compiler.Package.link (images.map (·.unit)), docs)

private def symbol (graph : Core.Checked) (file entry : String) : Core.Result String := do
  let candidates := graph.procs.filter fun q =>
    q.decl.origin == file && (q.decl.name == entry || q.decl.sourceName == entry ||
      (q.decl.sourceName.splitOn ".").getLast! == entry)
  if let some named := candidates.find? (·.decl.name == entry) then return named.decl.name
  match candidates with
  | [q] => return q.decl.name
  | [] => throw s!"unknown procedure '{entry}' in {file}"
  | _ => throw s!"select a concrete procedure: {String.intercalate ", " (candidates.map (·.decl.name))}"

deriving instance DecidableEq for Core.Check.Continuation, Source.Call, Source.Invocation,
  Source.CallMode, Source.SuppliedCall, Source.Instruction, Source.Line, Source.WordArithmetic,
  Core.IR.InterfaceMember, Source.Formal, Source.Field, Source.Exit, Source.LogicalCall,
  Source.Signature, Source.Procedure, Source.Declaration

/-- The selected line belongs to an indented body. Replay through that
    declaration, so cached offsets for later headers are never reused. -/
private def identicalCaller (project : Project) (doc : Document) (header text : String) : Bool := Id.run do
  let some (file,head) := Core.sourceLine? header | return false
  let some capture := project.images.toList.findSome? (fun (_,image) => do
    let a ← (← image.toOption).admitted
    a.sources.direct[file]?) | return false
  let some (imports,prepared) := capture.bodyInputs? | return false
  unless capture.text == doc.map.source && prepared.headers.contains head do return false
  let some row := (Source.Rows.all capture.text)[head-1]? | return false
  let read := fun src =>
    let stop := Source.Rows.endIndented src row.after
    Source.parseCore (src.extract 0 ⟨stop.byte⟩) (some doc.path) imports prepared
  let .ok before := read capture.text | return false
  let .ok after := read text | return false
  return decide (before.declarations = after.declarations)

/-- A package trial reuses the manifest and admits affected importers against
    the proposed line. The server retains its original project and buffers. -/
def inspect (doc : Document) (texts : Std.HashMap String String) (project : Option Project)
    (entry selector : String) (trials : List String) (shorten := false) : IO JsonOutput.Value := do
  if let some project := project then
    let (graph,docs) ← IO.ofExcept (link project)
    if let some (file,_) := docs.toList.find? (·.2.path == doc.path) then
      let name ← IO.ofExcept (symbol graph file entry)
      let sources := docs.toList.map fun (k,d) => (k,d.map.source)
      let site ← IO.ofExcept (point sources graph name selector)
      let overlay := docs.fold (fun m _ d => m.insert d.path d.map.source) texts
      let admit := fun replacement => do
        match replaceLine sources site.location replacement with
          | .error e => pure (.error e)
          | .ok (key,text) => do
            let path := docs[key]!.path
            let trial ← project.refresh (overlay.insert path text) (some path)
            pure ((link trial).map Prod.fst)
      let probe := fun replacement => do
        if let .ok (owner,text) := replaceLine sources site.location replacement then
          if owner == file && !docs.toList.any (fun (k,d) => k != file && d.path == doc.path) then
            if (graph.findProc? name).any (fun q => identicalCaller project doc q.decl.location text) then
              return .ok graph
        admit replacement
      let site ← if shorten then site.shorten sources graph probe else pure site
      let reports ← trials.mapM fun line => do return site.trial line (← admit line)
      return site.report reports
  let files ← Source.load doc.path texts.toList
  let graph ← IO.ofExcept (Compiler.fromFiles files)
  let name ← IO.ofExcept (symbol graph doc.path entry)
  IO.ofExcept (atSite files graph name selector trials shorten)

end Vive.Editor
