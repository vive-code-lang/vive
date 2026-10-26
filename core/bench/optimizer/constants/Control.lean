import Vive.LowLevel
import Vive.SourceFiles
import Vive.Optimize.Constants

open Vive

/-- The caller can discard a proven edge. The callee can fold arithmetic on
the success edge of a comparison whose input is unknown until runtime. -/
def main : IO Unit := do
  let doc ← readSource "bench/optimizer/constants/control.vive"
  let checked ← IO.ofExcept (LowLevel.compileDocument doc)
  let some f := checked.core.head? | throw (IO.userError "missing main")
  let edge := f.blocks.zipIdx.findSome? fun ((_, stmt), pc) =>
    match stmt with
    | .prim (.inl (.system (.test .eq ..))) yes no => some (pc, yes, no)
    | _ => none
  let some (pc, yes, no) := edge | throw (IO.userError "missing equality in control")
  let code := Optimize.Constants.optimize f
  let some (Language.Instr.jump target) := code[pc]?.join
    | throw (IO.userError "comparison was retained")
  unless target == yes && code[no]?.join.isNone do
    throw (IO.userError "constant edge or dead arm was retained")
  let some adjust := checked.core[1]? | throw (IO.userError "missing adjust")
  let adjusted := Optimize.Constants.optimize adjust
  for expected in ([8, 10] : List System.Word) do
    let found := adjusted.any fun stmt => match stmt with
      | some (.prim (.inl (.system (.set _ (.lit n)))) ..) => n == expected
      | _ => false
    unless found do throw (IO.userError s!"adjust did not propagate its equality to {expected}")
