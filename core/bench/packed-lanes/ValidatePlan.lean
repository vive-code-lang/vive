import Vive.Compiler.Load
import Vive.Core.Optimize.Loops.Ordered
open Vive.Core

private def selected (g : Checked) (p : CheckedProc) :=
  (Loops.discover p).regions.findSome? fun region => do
    let map ← Loops.Ordered.elements? g p region.header
    guard (map.selectedByte && map.input.bytes > 1 && map.output == .u8)
    return (region,map)

private def changed (g : Checked) (p : CheckedProc) (r : Loops.Region)
    (map : Loops.Ordered.Elements) : IO Nat := do
  let mut controls := 0
  for pc in r.members do
    let ins := p.code[pc]!
    let different : Instr := match ins with
      | .step _ yes no => .step (.set map.written (.lit 99)) yes no
      | _ => .jump map.finish
    if (selected g (p.withCode (p.code.set! pc different))).isSome then
      throw (IO.userError s!"changed write cursor or exit accepted at {p.decl.name}:{pc}")
    controls := controls + 1
  let .call name .. := map.invocation.op | throw (IO.userError "missing scalar invocation")
  let mapper ← IO.ofExcept (g.procedure name)
  for pc in [:mapper.code.size] do
    let replacement := mapper.withCode (mapper.code.set! pc (.ret false))
    let altered := {g with procs := g.procs.map fun f => if f.decl.name == name then replacement else f}
    if (selected altered p).isSome then
      throw (IO.userError s!"bypassed a refused mapper at {name}:{pc}")
    controls := controls+1
  return controls

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected source")
  let program ← Vive.Compiler.load file
  let mut controls := 0
  for p in program.procs do
    let name := p.decl.name
    if let some (r,map) := selected program p then
      unless name.startsWith "lane" do throw (IO.userError s!"unexpected selection {name}")
      controls := controls + (← changed program p r map)
    else if name.startsWith "lane" then throw (IO.userError s!"missed {name}")
  unless controls > 0 do throw (IO.userError "no projected cases")
  IO.println s!"{controls} changed checked CFG/mapper selections refused"
