-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Traversal
import ViveProofs.Supplied

open Vive.Compiler.Correspondence ViveProofs

private def inspect (s : Supplied.Snapshot) : IO (Vive.Core.Result Unit) := do
  let t ← IO.ofExcept (Supplied.certify s "run")
  let graph := t.selected.graph
  let names := t.selected.named
  let some worker := Selection.symbolOf names ⟨"walk",[]⟩ | throw (IO.userError "missing walker")
  let some target := Selection.symbolOf names ⟨"visit",[]⟩ | throw (IO.userError "missing visitor")
  let q ← IO.ofExcept (graph.procedure worker)
  let some (.value source) ← IO.ofExcept (Whole.read t.catalog names worker) | throw (IO.userError "missing source")
  let program ← IO.ofExcept (Values.translate source t.selected.selection.context graph q)
  return do
    discard <| Iteration.certifyCalls program.checked.source q.decl.slots.length 0 target

run_cmd
  let lib := "../../surface/tests/libraries/mutable-bytes/provider.vive"
  let path ← IO.FS.realPath "../../surface/tests/libraries/scoped-byte-traversal/source.vive"
  let client ← Supplied.Snapshot.load path lib
  IO.ofExcept (← inspect client)

  -- Duplicating an invocation changes its call history even when a
  -- refusal or an idempotent visitor hides it in the public result.
  let text ← IO.FS.readFile path
  let invocation := "visit(input[logical..logical+1],logical,stop,refuse)?;"
  let twice := text.replace invocation (invocation ++ "\n        again := " ++ invocation)
  let altered ← Supplied.Snapshot.load path lib (.ofList [(path.toString,twice)])
  if (← inspect altered).isOk then throwError "accepted duplicate callback"
