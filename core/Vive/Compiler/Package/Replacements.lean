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

deriving instance DecidableEq for Core.ByteField, Core.ByteFields, Frontend.SourceDeclarations

private def sameInputs (deps : List Unit) (before after : List Source.Module) : Bool :=
  match coalesce deps with
  | .error _ => false
  | .ok dep =>
    match Frontend.packageDeclarations before dep.headers, Frontend.packageDeclarations after dep.headers with
    | .ok x, .ok y => decide (x = y)
    | _, _ => false

private theorem sameInputs_replay (hit : sameInputs deps before after) (check :
    Unit → Frontend.SourceDeclarations → List Source.Module → Core.Result α) :
    withDeclarations before deps check = withDeclarations after deps check := by
  unfold sameInputs at hit
  unfold withDeclarations
  cases dep : coalesce deps with
  | error _ => rfl
  | ok d =>
    simp only [dep] at hit
    cases a : Frontend.packageDeclarations before d.headers <;>
      cases b : Frontend.packageDeclarations after d.headers <;> simp [a,b] at hit
    simp [bind,Except.bind,a,b,hit]

/-- If the same request produces identical inputs to Core, its first
    admission suffices. A logical module has extra refinement and privacy
    inputs. An external contract must be checked again on the overlay. -/
private def sameProgram (r : SourceRequest) (deps : List Unit)
    (before after : List Source.Module) : Bool := Id.run do
  if r.contract.isSome || !(r.logicalModules.getD []).isEmpty then return false
  -- Avoid extra declaration passes when an edit moved a source row.
  for a in before, b in after do
    for x in a.declarations, y in b.declarations do
      if x.header.number != y.header.number || x.body.size != y.body.size then return false
      for i in x.body, j in y.body do
        if i.number != j.number then return false
  return sameInputs deps before after

private def compareModules (before after : List Source.Module) (allowLocalRenaming : Bool) : Except String PUnit := do
  unless before.length == after.length do throw "changed source modules"
  for (a,b) in before.zip after do
    let name := a.file.getD "<source>"
    unless a.file == b.file && a.dependencies == b.dependencies && a.declarations.size == b.declarations.size do
      throw s!"changed declaration set in {name}"
    for (x,y) in a.declarations.zip b.declarations do
      unless Inspect.sameDeclaration x y allowLocalRenaming do throw s!"changed declaration at {x.header.location}"

private def compareFrames (before after : Admitted) (allowLocalRenaming : Bool) : Except String PUnit := do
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
    dependencies. Each trial uses the initial reader. Read disjoint successes
    together in a fresh overlay. Neither image needs optimizer summaries. -/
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
  let before ← input.admit request deps [] (summaries := false)
  try
    if !selected.isEmpty then
      let changed ← loadSources request deps (some overlay)
      if sameProgram request deps before.modules changed.modules then
        IO.ofExcept (compareModules before.modules changed.modules allowLocalRenaming)
      else
        let after ← changed.admit request deps before.product.cache (summaries := false)
        IO.ofExcept (compareModules before.modules after.modules allowLocalRenaming)
        IO.ofExcept (compareFrames before after allowLocalRenaming)
    return Json.mkObj (("joint",toJson true) :: result)
  catch e =>
    return Json.mkObj (("joint",toJson false) :: ("reason",toJson e.toString) :: result)

end Vive.Compiler.Package
