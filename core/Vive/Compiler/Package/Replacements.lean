-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Package.Load
import Vive.Compiler.Correspondence.Link.Frame
import Vive.Compiler.Inspect.Replacements

namespace Vive.Compiler.Package
open Lean (Json toJson)

/-- Surface materialization records the disk spellings before projecting
    mixed-module headers and bodies into the physical input. -/
private def LoadedSources.authored (input : LoadedSources) (root : System.FilePath) :
    IO (Std.HashMap String String) := do
  let mut texts := Std.HashMap.ofList input.files.sourceTexts
  if let some index := input.prepared.index? then
    for unit in index.units do
      let file ← Surface.ModuleGraph.overlayPath (root / unit.disk)
      texts := texts.insert file.toString unit.contents
  return texts

private def compareSources (before after : Admitted) (allowLocalRenaming : Bool) : Except String PUnit := do
  unless before.modules.length == after.modules.length do throw "changed source modules"
  for (a,b) in before.modules.zip after.modules do
    let name := a.file.getD "<source>"
    unless a.file == b.file && a.dependencies == b.dependencies && a.declarations.size == b.declarations.size do
      throw s!"changed declaration set in {name}"
    for (x,y) in a.declarations.zip b.declarations do
      unless Inspect.sameDeclaration x y allowLocalRenaming do throw s!"changed declaration at {x.header.location}"
  -- Both admissions use the same dependencies. Compare the retained
  -- frames directly without linking two fresh SSA graphs per worker.
  let xs := before.product.image.members
  let ys := after.product.image.members
  unless xs.length == ys.length do throw "changed procedure set"
  for (x,y) in xs.zip ys do
    let bodies := match x.body, y.body with
      | none, none => true
      | some a, some b => a.decl.name == b.decl.name &&
          if allowLocalRenaming then decide (Correspondence.Link.SameFrame a.decl b.decl ∧ a.code = b.code)
          else Correspondence.Link.sameCode a.decl b.decl a.code b.code
      | _, _ => false
    unless bodies && x.signature.name == y.signature.name &&
        decide (Correspondence.Link.SameFrame x.signature y.signature) do
      throw s!"changed frame or instructions in '{x.signature.name}'"

/-- Inspect range replacements against the source package and its selected
    dependencies. Each trial uses the initial reader. The second admission
    checks disjoint successes together in the ordinary package overlay. -/
def inspectReplacements (request : SourceRequest) (deps : List Unit)
    (edits : Array Inspect.Replacement) (allowLocalRenaming explain := false) : IO Json := do
  let root ← IO.FS.realPath request.directory
  let input ← loadSources request deps (some {}) (retainReaderTypes := true)
  let texts ← input.authored root
  let mut paths : Std.HashMap String String := {}
  for e in edits do
    if paths.contains e.file then continue
    let disk := root / e.file
    let path ← if texts.contains disk.toString then pure disk else Surface.ModuleGraph.overlayPath disk
    paths := paths.insert e.file path.toString
  let proposed := if explain then edits else #[]
  let edits := edits.map fun e => {e with file := paths[e.file]!}
  let aliases := texts.toList.map fun (path,_) =>
    (request.identity ++ "/" ++ path.drop (root.toString.length+1), path)
  let (reads,issues) ← IO.ofExcept (Inspect.readReplacements input.files texts edits aliases allowLocalRenaming explain)
  let (selected,overlay) := Inspect.selectReplacements texts edits reads
  let result := [("trials",toJson reads),("selected",toJson selected)]
  let result := if !explain then result else
    let reasons := issues.map fun (i,issue) => (toString i,toJson {issue with file := proposed[i]!.file})
    ("reasons",Json.mkObj reasons) :: result
  let before ← input.admit request deps []
  try
    if !selected.isEmpty then
      let after ← admitSources request deps before.product.cache (some overlay)
      IO.ofExcept (compareSources before after allowLocalRenaming)
    return Json.mkObj (("joint",toJson true) :: result)
  catch e =>
    return Json.mkObj (("joint",toJson false) :: ("reason",toJson e.toString) :: result)

end Vive.Compiler.Package
