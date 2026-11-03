import Vive.Compiler.Load
import Vive.Core.Optimize.Loops.Affine

open Vive.Core

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected affine loop fixture")
  let g ← Vive.Compiler.load file
  let effects := Loops.EffectPlan.build g (InputPlan.analyze g)
  for (name,kind) in [("transpose_band","tile"),("fill_columns","interchange"),
                      ("pointwise_pair","fusion"),("read_pairs","strip-mine"),
                      ("last_column_sample","interchange"),("row_pair","fusion"),
                      ("read_volume","interchange")] do
    let p ← IO.ofExcept (g.procedure name)
    let info := Loops.discover p
    let defs := Loops.Definitions.build p
    let facts := info.regions.map defs.facts
    let plans := Loops.Affine.select g p info facts effects
    let choices := plans.map (·.kindName)
    unless choices.contains kind do throw (IO.userError s!"{name}: expected {kind}, got {choices}")
  let p ← IO.ofExcept (g.procedure "shifted_pair")
  let info := Loops.discover p
  let facts := info.regions.map (Loops.Definitions.build p).facts
  let plans := Loops.Affine.select g p info facts effects
  if plans.any (·.kind == .fusion) then throw (IO.userError "fused a read of a future producer byte")
