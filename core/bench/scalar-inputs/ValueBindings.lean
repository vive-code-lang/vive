import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Run
import Vive.Frontend

open Vive.Core

private def signature (p : Checked) (root : String) : Result (List (String × Ty × Bool × Bool × Bool × Bool)) := do
  let some proc := p.procs.find? (·.decl.name == root) | throw s!"missing '{root}'"
  let d := proc.decl
  return d.args.map fun s =>
    (s.name, s.ty, d.valueInputs.contains s.name, s.live, d.liveOnExit true s, d.liveOnExit false s)

def main (args : List String) : IO UInt32 := do
  let [path] := args | return (2 : UInt32)
  let p ← Vive.Compiler.load path
  let original ← IO.ofExcept <| signature p "advance"
  let specialized ← IO.ofExcept <| lowerKeys p "advance"
  let again ← IO.ofExcept <| lowerKeys specialized "advance"
  for stage in [specialized, again] do
    unless (← IO.ofExcept <| signature stage "advance") == original do
      throw <| IO.userError "specialization changed the public signature"
  let wrong := runHostObserved p "advance" [.bytes ⟨#[]⟩, .word 10, .word 0]
  unless (match wrong with
    | .error msg => msg == "'mirror': expected word host input"
    | .ok _ => false) do throw <| IO.userError "host input error lost its declared source name"
  let generic ← IO.ofExcept <| lowerKeys p "value_generic"
  let some moved := generic.procs.find? (·.decl.valueInputs.contains "count")
    | throw <| IO.userError "missing specialized value input"
  unless moved.decl.args[1]!.ty == .named "Box" [] do
    throw <| IO.userError "restoring value inputs lost the concrete argument type"
  return (0 : UInt32)
