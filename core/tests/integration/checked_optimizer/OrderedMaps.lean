import Vive.Compiler.Load
import Vive.Core.KeyLower
import Vive.Core.Optimize.Access
import Vive.Core.Optimize.Constants
import Vive.Core.Optimize.EffectSummary
import Vive.Core.Optimize.Loops.Ordered

open Vive.Core

/-- Move every nonentry instruction while preserving the original checked
    edges. Selection must follow data flow rather than physical adjacency. -/
private def reversedLayout (p : CheckedProc) : CheckedProc := Id.run do
  let target := fun pc => if pc == 0 then 0 else p.code.size-pc
  let relocated := (Array.range p.code.size).map fun pc => p.code[target pc]!.retarget target
  return {p.withCode relocated with
    occupancy := (Array.range p.code.size).map fun pc => p.occupancy[target pc]!
    cleanup := .explicit ((Array.range p.code.size).map fun pc => p.unwindAt (target pc))}

private def selected (g : Checked) (p : CheckedProc) :=
  (Loops.discover p).regions.findSome? fun r => Loops.Ordered.elements? g p r.header

def LoopPlanCases.orderedMaps (path : String) : IO Unit := do
  let g ← IO.ofExcept (lowerKeys (← Vive.Compiler.load path) "pcm_packet")
  let inputs := InputPlan.analyze g
  let effects := EffectPlan.build g inputs
  let mut maps := 0
  for original in g.procs do
    let some spec := original.decl.byteMap | continue
    let p ← IO.ofExcept (Optimizer.simplifyAccesses (Optimizer.constants original inputs) inputs effects)
    for variant in [p,reversedLayout p] do
      let some actual := selected g variant | throw (IO.userError s!"lost element map {p.decl.name}")
      unless actual.input == spec.input && actual.output == spec.output &&
          actual.zeroIdentity == (spec.capture == some .word) do
        throw (IO.userError s!"incorrect byte mapping or zero-capture specialization at {p.decl.name}")
    -- The declaration must not override the checked store's width or byte order.
    let wrong : ByteLayout := if spec.output == .u16le then .u16be else .u16le
    let changed := p.code.map fun
      | .step (.byteStore dst index value _) yes no => .step (.byteStore dst index value wrong) yes no
      | ins => ins
    if (selected g (p.withCode changed)).isSome then
      throw (IO.userError s!"replaced a different store layout in {p.decl.name}")
    maps := maps+1
  unless maps == 6 do throw (IO.userError s!"expected six concrete packet maps, observed {maps}")
  IO.println "Six concrete PCM/DAUD maps recovered across folded and permuted SSA graphs."
