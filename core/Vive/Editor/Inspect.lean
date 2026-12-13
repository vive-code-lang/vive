-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project.Linked
import Vive.Compiler.Entries
import Vive.Compiler.Inspect
import Vive.Core.Declarations

namespace Vive.Editor

open Compiler.Inspect

/-- Cached headers include inline body tokens. Reuse a header only for edits
    below it, and stop before any later header whose offsets may have moved. -/
private def identicalCaller (project : Project) (doc : Document) (file : String) (site : Point) (text : String) : Bool := Id.run do
  let some row := site.header? | return false
  let some capture := project.images.toList.findSome? (fun (_,image) => do
    let a ← (← image.toOption).admitted
    a.sources.direct[file]?) | return false
  let some (imports,prepared) := capture.bodyInputs? | return false
  unless capture.text == doc.map.source do return false
  let some h := prepared.headers[row.number]? | return false
  let last := row.through h.trailing
  let .ok (_,at_) := site.source | return false
  if at_.number ≤ last.number then return false
  let read := fun src =>
    let stop := Source.Rows.endIndented src last.after
    Source.parseCore (src.extract 0 ⟨stop.byte⟩) (some doc.path) imports prepared
  let .ok before := read capture.text | return false
  let .ok after := read text | return false
  return decide (before.declarations = after.declarations)

/-- A package trial reuses the manifest and admits affected importers against
    the proposed line. The server retains its original project and buffers. -/
def inspect (doc : Document) (texts : Std.HashMap String String) (project : Option Project)
    (entry selector : String) (trials : List String) (shorten := false)
    (library? : Option _root_.System.FilePath := none) : IO JsonOutput.Value := do
  if let some project := project then
    let input ← IO.ofExcept project.link
    let graph := input.checked
    let docs := input.documents
    if let some (file,_) := docs.toList.find? (·.2.path == doc.path) then
      let name ← IO.ofExcept (Compiler.Entries.inFile graph file entry)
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
  let inspectFiles := fun (files : Source.Files) => IO.ofExcept do
    let graph ← Compiler.fromFiles files
    let name ← Compiler.Entries.inspectFile graph files doc.path entry
    atSite files graph name selector trials shorten
  let providers ← Surface.ModuleGraph.providerPaths library?.toList texts
  inspectFiles (← Source.loadEntry doc.path texts.toList providers)

end Vive.Editor
