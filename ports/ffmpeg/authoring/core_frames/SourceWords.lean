-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Load
import Vive.Core.SSA.Print
import Lean.Data.Json

open Lean Vive

private def canonicalHeader (words : List String) : List String := Id.run do
  unless words.contains "proc" do return words
  let (preamble, frame) := words.span (· != "in")
  let .ok sig := Source.Signature.parse frame | return words
  -- Exit clauses describe the occupied entry positions. The ABI keeps their
  -- order in the entry frame, even when an exit spells those names differently.
  return preamble ++ frame.takeWhile (· != "ok") ++ ["ok"] ++ (sig.exitFields sig.ok).mergeSort ++
    ["err"] ++ (sig.exitFields sig.err).mergeSort

private def checkLift (path : System.FilePath) (changes : Std.HashMap String String) : IO (List String) := do
  let files ← Source.load path
  let canonical := (← IO.FS.realPath path).toString
  unless changes.contains canonical && files.texts.any (fun t => t.1 == canonical) do
    throw (IO.userError s!"{path}: replacement did not select the input module")
  let lifted := {files with texts := files.texts.map fun (name,text) =>
    (name,(changes[name]?).getD text)}
  let before ← IO.ofExcept files.modules
  let after ← IO.ofExcept lifted.modules
  let headers := fun (modules : List Source.Module) =>
    modules.flatMap fun m => m.declarations.toList.map fun d => canonicalHeader d.header.words
  let original := headers before
  let translated := headers after
  unless original == translated do
    let diff := (original.zip translated).find? fun (x,y) => x != y
    throw (IO.userError s!"{path}: Surface changed a declaration or its frame: {repr diff}")
  let a ← IO.ofExcept ((Compiler.check before).mapError fun e => s!"input Core program: {e}")
  let b ← IO.ofExcept ((Compiler.check after).mapError fun e => s!"translated Surface program: {e}")
  unless a.procs.length == b.procs.length do
    throw (IO.userError s!"{path}: Surface changed the procedure set")
  for (x,y) in a.procs.zip b.procs do
    let old := x.graph.format x.decl
    let new := y.graph.format y.decl
    unless old == new do
      let mismatch := ((old.splitOn "\n").zip (new.splitOn "\n")).find? fun (l,r) => l != r
      throw (IO.userError s!"{path}: {x.decl.name} changed checked SSA: {repr mismatch}")
  return files.texts.map Prod.fst

/-- Parse each input with the same source frontend used by native exports. -/
def main (paths : List String) : IO Unit := do
  if let "check" :: inputs := paths then
    let (originals,candidates) := inputs.splitAt (inputs.length / 2)
    let mut changes : Std.HashMap String String := {}
    for (path,candidate) in originals.zip candidates do
      changes := changes.insert (← IO.FS.realPath path).toString (← IO.FS.readFile candidate)
    let mut seen : Std.HashSet String := {}
    for path in originals do
      let canonical := (← IO.FS.realPath path).toString
      unless seen.contains canonical do
        for checked in (← checkLift path changes) do seen := seen.insert checked
    return
  for path in paths do
    let m ← IO.ofExcept (Vive.Source.parse (← IO.FS.readFile path) (some path))
    let decls := m.declarations.map fun d => Json.mkObj [
      ("line", toJson d.header.number), ("head", toJson d.header.words),
      ("body", toJson (d.body.map fun row => (row.number, row.words)))]
    IO.println (toJson decls).compress
