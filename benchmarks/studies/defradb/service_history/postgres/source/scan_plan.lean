import Vive.Compiler.Load
import Vive.Core.Optimize.Pipeline

open Vive.Core

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the staged HAVING Core source")
  let checked ← Vive.Compiler.load file
  let program ← IO.ofExcept (Optimizer.run checked "having_split")
  for fn in program.procedures do
    if fn.proc.decl.name.endsWith "next_event" then
      for (pc, scan) in fn.patterns.predicates.toList do
        match scan.rejections with
        | .distinct => IO.println s!"{fn.proc.decl.name} pc={pc} distinct rejection targets"
        | .one reject =>
          -- The private procedure returns its fifth argument, the event offset.
          let terminal := scan.terminal fn.proc [4] reject
          IO.println s!"{fn.proc.decl.name} pc={pc} one reject={reject} terminal={terminal} cursor={scan.cursor} loaded={scan.value} finish={scan.finish} short={scan.short}"
