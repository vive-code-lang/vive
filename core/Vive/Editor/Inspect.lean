-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project.Linked
import Vive.Compiler.Entries
import Vive.Compiler.Inspect
import Vive.Core.Declarations

namespace Vive.Editor

open Compiler.Inspect

private def symbol (graph : Core.Checked) (file entry : String) : Core.Result String :=
  Compiler.Entries.select (graph.procs.filter (·.decl.origin == file)) file entry

/-- The selected line belongs to an indented body. Replay through that
    declaration, so cached offsets for later headers are never reused. -/
private def identicalCaller (project : Project) (doc : Document) (file : String) (site : Point) (text : String) : Bool := Id.run do
  let some row := site.header? | return false
  let some capture := project.images.toList.findSome? (fun (_,image) => do
    let a ← (← image.toOption).admitted
    a.sources.direct[file]?) | return false
  let some (imports,prepared) := capture.bodyInputs? | return false
  unless capture.text == doc.map.source && prepared.headers.contains row.number do return false
  let start : Source.Rows.Cursor := ⟨row.slice.startPos.byteIdx,row.number-1⟩
  let read := fun src =>
    let stop := Source.Rows.endIndented src (start.row src).after
    Source.parseCore (src.extract 0 ⟨stop.byte⟩) (some doc.path) imports prepared
  let .ok before := read capture.text | return false
  let .ok after := read text | return false
  return decide (before.declarations = after.declarations)

/-- A package trial reuses the manifest and admits affected importers against
    the proposed line. The server retains its original project and buffers. -/
def inspect (doc : Document) (texts : Std.HashMap String String) (project : Option Project)
    (entry selector : String) (trials : List String) (shorten := false) : IO JsonOutput.Value := do
  if let some project := project then
    let input ← IO.ofExcept project.link
    let graph := input.checked
    let docs := input.documents
    if let some (file,_) := docs.toList.find? (·.2.path == doc.path) then
      let name ← IO.ofExcept (symbol graph file entry)
      let sources := docs.toList.map fun (k,d) => (k,d.map.source)
      let site ← IO.ofExcept (point sources graph name selector)
      let overlay := docs.fold (fun m _ d => m.insert d.path d.map.source) texts
      let admit := fun (probe : Bool) replacement => do
        match site.replaceLine replacement with
        | .error e => pure (.error e)
        | .ok (key,text) => do
          if probe && key == file && !docs.toList.any (fun (k,d) => k != file && d.path == doc.path) &&
              identicalCaller project doc file site text then
            return .ok graph
          let path := docs[key]!.path
          let trial ← project.refresh (overlay.insert path text) (some path)
          pure (trial.link.map (·.checked))
      let site ← if shorten then site.shorten graph (admit true) else pure site
      let reports ← trials.mapM fun line => do return site.trial line (← admit false line)
      return site.report reports
  let files ← Source.load doc.path texts.toList
  let graph ← IO.ofExcept (Compiler.fromFiles files)
  let name ← IO.ofExcept (symbol graph doc.path entry)
  IO.ofExcept (atSite files graph name selector trials shorten)

end Vive.Editor
