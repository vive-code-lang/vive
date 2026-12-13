-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import Lean.Data.Json

/-! Try one supplied Core provider across a batch of captured clients.
    The JSON row records either the admission diagnostic or the concrete
    local root names of each successful binding. -/
open Vive.Compiler.Coverage Lean

private def provider (clients : Array String) (path : String) : IO Json := do
  let rows ← clients.mapM fun c => do
    try
      let i ← loadFile c (some path)
      return toJson ((inventoryEntries i.program (ownedByFile i.root)).map (·.decl.name))
    catch e => return Json.str e.toString
  return .arr rows

def main (args : List String) : IO Unit := do
  let path :: flags := args | throw <| IO.userError "expected client list"
  let input ← IO.FS.readFile path
  let clients : Array String ← IO.ofExcept ((Json.parse input).bind Lean.fromJson?)
  if flags == ["preflight"] then
    for path in clients do
      try
        let files ← Vive.Source.load path
        IO.println (toJson (files.texts.map Prod.fst)).compress
      catch e => IO.println (Json.str e.toString).compress
    return
  for path in flags do
    IO.println (← provider clients path).compress
