import Vive.Compiler.Load
import Vive.Core.Check
import Vive.Core.PackedLane
import Vive.Frontend
open Vive.Core

private def checkEntry (p : Checked) (f : CheckedProc) (plan : PackedLane.Plan p f) : IO Nat := do
  let .step _ body finish := f.code[plan.head]! | throw (IO.userError "expected map header")
  let .step _ _ bad := f.code[plan.head]! | throw (IO.userError "expected fallible step")
  let mut count := 0
  for i in [body:finish] do
    let ins := f.code[i]!
    let mismatch := match ins with
      | .step _ y no => IR.Instruction.step (.set plan.body.written (.lit 99)) y no
      | .jump _ => Instr.jump finish
      | _ => Instr.ret false
    let changed := {f with code := f.code.set! i mismatch}
    if (PackedLane.analyze p changed).isSome then throw (IO.userError s!"changed {f.decl.name} body instruction {i} still selected")
    count := count+1
  let changed := {f with code := f.code.set! plan.head (.step (.cmp .eq (.reg plan.body.read) (.reg plan.body.length)) body bad)}
  if (PackedLane.analyze p changed).isSome then throw (IO.userError "inverted header accepted")
  for i in [0,1,2] do
    let other := {plan.mapper with code := plan.mapper.code.set! i (.ret false)}
    let program := {p with procs := p.procs.map fun proc => if proc.decl.name == other.decl.name then other else proc}
    if (PackedLane.analyze program f).isSome then throw (IO.userError s!"changed mapper {i} still selected")
  return count+4

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected source")
  let p ← Vive.Compiler.load file
  let mut controls := 0
  for f in p.procs do
    let name := f.decl.name
    if let some plan := PackedLane.analyze p f then
      unless name.startsWith "lane" do throw (IO.userError s!"unexpected selection {name}")
      controls := controls+(← checkEntry p f plan)
    else if name.startsWith "lane" then throw (IO.userError s!"missed {name}")
  if controls == 0 then throw (IO.userError "no mapped cases")
  IO.println s!"{controls} changed checked CFG/mapper selections refused"
