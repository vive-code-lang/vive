-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Compiler.Coverage.File
import Lean.Data.Json

/-! Try one supplied Core provider across a batch of captured clients.
    The JSON row records either the admission diagnostic or the concrete
    local root names of each successful binding. -/
open Vive.Compiler.Coverage Lean
abbrev Graph := Vive.Surface.ModuleGraph

private def load (path : String) : IO (Except String Graph) := do
  try return .ok (← Vive.Surface.ModuleGraph.load path)
  catch e => return .error e.toString

private def query (source : ProviderSource) (g : Graph) : Json :=
  match source.bind g with
  | .error e => .str e
  | .ok i => toJson ((inventoryEntries i.program (ownedByFile i.root)).map (·.decl.name))

private def provider (clients : Array Graph) (path : String) : IO Json := do
  try
    let source ← IO.ofExcept (ProviderSource.admit (← Vive.Source.load path))
    return .arr (clients.map (query source))
  catch e => return .str e.toString

def main (args : List String) : IO Unit := do
  let path :: flags := args | throw <| IO.userError "expected client list"
  let input ← IO.FS.readFile path
  let clients : Array String ← IO.ofExcept ((Json.parse input).bind Lean.fromJson?)
  if flags == ["preflight"] then
    for path in clients do
      match ← load path with
      | .error why => IO.println (Json.str why).compress
      | .ok g =>
        let paths := g.modules.toList.map (·.path)
        IO.println (toJson paths).compress
    return
  let clients ← clients.mapM fun c => do IO.ofExcept (← load c)
  for path in flags do
    IO.println (← provider clients path).compress
