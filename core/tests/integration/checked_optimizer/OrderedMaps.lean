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

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected PCM packet source")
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
    -- A declaration remains a hint if an edited checked body masks out a bit.
    if let some pc := p.code.findIdx? (fun i => i matches .step (.bin .band _ _ (.lit 255)) ..) then
      let changed := p.code.modify pc fun ins => match ins with
        | .step (.bin .band d a _) yes no => .step (.bin .band d a (.lit 254)) yes no
        | _ => ins
      if (selected g (p.withCode changed)).isSome then
        throw (IO.userError s!"replaced an observable output mask in {p.decl.name}")
    maps := maps+1
  unless maps == 6 do throw (IO.userError s!"expected six concrete packet maps, observed {maps}")
  IO.println "Six concrete PCM/DAUD maps recovered across folded and permuted SSA graphs."
