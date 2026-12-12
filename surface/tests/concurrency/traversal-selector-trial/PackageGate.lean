-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Pipeline
import Vive.Surface.Declarations

open Vive.Surface

/-- Package preparation calls checkUnits without the standalone feature switch. -/
def main (args : List String) : IO Unit := do
  let [fixture] := args | throw (IO.userError "expected window.vive")
  let unit ← IO.ofExcept (parseModule fixture (← IO.FS.readFile fixture))
  match Pipeline.checkUnits #[(fixture,unit)] with
  | .ok _ => throw (IO.userError "package pipeline admitted the standalone selector")
  | .error why =>
    unless (why.splitOn "S_TRAVERSAL").length == 2 &&
        (why.splitOn "standalone non-owning value profile").length == 2 do
      throw (IO.userError why)
  let ordinary := "module old; domain W=0..10; pub run(x:W)->W { traverse := x; return traverse; }"
  let legal ← IO.ofExcept (parseModule "old.vive" ordinary)
  discard <| IO.ofExcept (Pipeline.checkUnits #[("old.vive",legal)])
  IO.println "package pipeline refused the selector and admitted the ordinary identifier"
