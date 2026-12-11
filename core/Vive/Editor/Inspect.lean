-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Editor.Project.Linked
import Vive.Compiler.Coverage.Provider
import Vive.Compiler.Entries
import Vive.Compiler.Inspect
import Vive.Core.Declarations

namespace Vive.Editor

open Compiler.Inspect

/-- Admit a value client against the same captured provider for each trial.
    Only the selected source line changes between independent proposals. -/
private def inspectClient (files : Source.Files) (client : Surface.ModuleGraph)
    (entry selector : String) (trials : List String) (shorten : Bool) : Core.Result JsonOutput.Value := do
  let provider ← Compiler.Coverage.ProviderSource.admit files
  let input ← provider.link client
  let name ← Compiler.Entries.inFile input.program client.modules[0]!.path entry
  let sources := client.modules.toList.map fun u => (u.path,u.source)
  let site ← point sources input.program name selector
  let docs := Std.HashMap.ofList sources
  let admit : String → Core.Result Core.Checked := fun line => do
    let (path,text) ← site.replaceLine line
    let changed ← Surface.ModuleGraph.restore client.capture (docs.insert path text)
    return (← provider.link changed).program
  let site := if shorten then Id.run (site.shorten input.program admit) else site
  return site.report (trials.map fun line => site.trial line (admit line))

/-- Cached headers include inline body tokens. Reuse a header only for edits
    below it, and stop before any later header whose offsets may have moved. -/
private def identicalCaller (project : Project) (doc : Document) (file : String) (site : Point) (text : String) : Bool := Id.run do
  if site.location == site.original.decl.location then return false
  let some row := site.header? | return false
  let some capture := project.images.toList.findSome? (fun (_,image) => do
    let a ← (← image.toOption).admitted
    a.sources.direct[file]?) | return false
  let some (imports,prepared) := capture.bodyInputs? | return false
  unless capture.text == doc.map.source && prepared.headers.contains row.number do return false
  let read := fun src =>
    let stop := Source.Rows.endIndented src row.after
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
    let name ← Compiler.Entries.inFile graph doc.path entry files.surfaceModules[doc.path]?
    atSite files graph name selector trials shorten
  if let some library := library? then
    if Surface.Preamble.present doc.map.source then
      let client ← Surface.ModuleGraph.load doc.path (some doc.map.source) texts
      let providers ← Surface.ModuleGraph.providerPaths [library] texts
      if client.frames.isEmpty then
        let files ← Source.loadRoots providers texts.toList
        return ← IO.ofExcept (inspectClient files client entry selector trials shorten)
      let (files,_) ← Source.loadEntry doc.path texts.toList (some client) providers
      return ← inspectFiles files
  inspectFiles (← Source.load doc.path texts.toList)

end Vive.Editor
