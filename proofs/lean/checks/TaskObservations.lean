-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Correspondence.Framed.Certificate
import Vive.Compiler.Correspondence.Framed.TaskDuty.Report
import Vive.Compiler.Correspondence.Reader
import Vive.Core.KeyLower
import Vive.Source.Module

open Vive Vive.Compiler.Correspondence

run_cmd
  for (name,count) in [("source",3),("partition",3),("readers",4),("inputs",3),("nested",2),("records",1),("quoted",1)] do
    let file := FileSource.of (← Source.load s!"../../surface/tests/concurrency/scopes/{name}.vive")
    let input ← IO.ofExcept file.check
    let reader := report (some file) input
    let (graph,named) ← IO.ofExcept (input.prepareRoots "run")
    let v ← IO.ofExcept (Selection.validate reader.src input graph named "run")
    let cert ← IO.ofExcept (Whole.certify reader.catalog v)
    discard <| IO.ofExcept (Framed.certify cert)
    let table ← IO.ofExcept (Framed.TaskDuty.inventory cert)
    unless (table.val.map (·.bindings.length)).sum == count do throwError "missing scoped observation"

/- Disposal is legal for an ordinary empty product. It cannot witness
    consumption of an observation on the branch that skipped unpack. -/
run_cmd
  let text := "record Ticket\npub fn run(n:word)\n  let t:Ticket\n  pack t\n  if n == 0\n    unpack t\n  else\n    drop t\n"
  let graph ← IO.ofExcept (Compiler.fromFiles {texts := [("manual.vive",text)]})
  let q ← IO.ofExcept (graph.procedure "run")
  let some slot := Framed.TaskDuty.place q "t" | throwError "missing ticket"
  if (Framed.TaskDuty.certify slot graph q).isOk then throwError "accepted disposal as observation"
