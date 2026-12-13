-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Source.Module
import ViveProofs.Surface.Frontend
import Vive.Compiler.Correspondence.Iteration.Cells.Reader

open Vive.Compiler.Correspondence

private def inspect (files : Vive.Source.Files) : IO (Vive.Core.Result Unit) := do
  let t ← IO.ofExcept (ViveProofs.Surface.certify files "walk")
  let graph := t.selected.graph
  let names := t.selected.named
  let q ← IO.ofExcept (graph.procedure "walk")
  let some (.framed source) ← IO.ofExcept (Whole.read (fileCatalog files t.input) names "walk")
    | throw (IO.userError "missing walker source")
  let (name,types) ← IO.ofExcept (source.invocation "visit")
  let some target := Selection.symbolOf names ⟨name,types⟩ | throw (IO.userError "missing visitor")
  let program ← IO.ofExcept (Frame.translate source t.selected.selection.context graph q)
  return do
    let layout : Iteration.Cells.Layout := {base := 1, count := 2, parent := 0, argument := 1}
    discard <| Iteration.Cells.certify program.source q.decl.slots.length 0 target layout

run_cmd
  let path ← IO.FS.realPath "../../surface/spec/examples/byte-walk.vive"
  let client ← Vive.Source.load path
  IO.ofExcept (← inspect client)

  -- Each mutation still admits the worker. The callback certificate
  -- must detect changed multiplicity, coordinates or requested count.
  let text ← IO.FS.readFile path
  let invocation := "visit(edit input[logical,1], logical, stop)?"
  for (old,wrong) in [(invocation, invocation ++ "\n    " ++ invocation),
      ("], logical, stop)", "], 0, stop)"),
      ("..count","..stop"), ("..count","..=count")] do
    let altered ← Vive.Source.load path [(path.toString,text.replace old wrong)]
    if (← inspect altered).isOk then throwError "accepted {wrong} in place of {old}"
