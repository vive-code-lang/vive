-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.Command
import Vive.Compiler.Coverage.File
import Vive.Editor.Edits
import Vive.JsonOutput

open Vive Vive.Compiler

private structure Options where
  without : Array String := #[]
  positional : Array String := #[]
  features : Array String := #[]
  library : Option System.FilePath := none
  metadata : Option System.FilePath := none

private def parse (opts : Options) : List String → Option Options
  | [] => some opts
  | "--core-library" :: file :: rest =>
    if opts.library.isSome then none else parse {opts with library := some file} rest
  | "--host-types" :: file :: rest =>
    if opts.metadata.isSome then none else parse {opts with metadata := some file} rest
  | "--without" :: pass :: rest => parse {opts with without := opts.without.push pass} rest
  | "--feature" :: name :: rest => parse {opts with features := (opts.features.push "--feature").push name} rest
  | ["--feature"] | ["--core-library"] | ["--host-types"] | ["--without"] => none
  | key :: rest => parse {opts with positional := opts.positional.push key} rest

private def Options.query (opts : Options) (project : Bool) : Option Coverage.Query := do
  if project then
    guard (opts.library.isNone && opts.metadata.isNone && opts.without.isEmpty)
  else guard opts.features.isEmpty
  if !opts.without.isEmpty then
    let [name] := opts.positional.toList | none
    guard (!name.startsWith "--")
    return .external name opts.without.toList
  match opts.positional.toList with
  | [] => return if project then .entries else .exports
  | ["--typing"] => return .typing
  | ["--entries"] => return .entries
  | [name,"--waits"] => return .waits name
  | [name] => return .procedure name
  | _ => none

private def loadProject (path : String) (features : Array String) : IO Coverage.FileInput := do
  let project ← Editor.Project.load (#[path] ++ features)
  let input ← IO.ofExcept (← project.refresh {} none).link
  return ⟨input.checked,(project.packages.back?.map (·.request.identity)).getD "",input.evidence⟩

private def usage : IO UInt32 := do
  IO.eprintln Coverage.usage
  return 2

private def run (path : System.FilePath) (opts : Options) : IO UInt32 := do
  let project := (← path.isDir) || path.extension == some "toml" || path.extension == some "vpkg"
  let some query := opts.query project | return ← usage
  let input ← if project then loadProject path.toString opts.features else do
    let entry ← Surface.ModuleGraph.entryPath path
    let library ← opts.library.mapM (Surface.ModuleGraph.entryPath ·)
    Coverage.loadFile entry library (← opts.metadata.mapM IO.FS.readFile)
  IO.println (← IO.ofExcept (input.query query)).compress
  return 0

def main (args : List String) : IO UInt32 := do
  if args == ["--edit-index"] then return ← Editor.Edits.run
  let path :: flags := args | return ← usage
  let some opts := parse {} flags | return ← usage
  try return ← run path opts
  catch err => IO.eprintln (toString err); return 1
