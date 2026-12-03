-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Traversal

open Vive.Compiler.Correspondence

run_cmd
  -- Reassigning the source endpoint, sharing a return across the body
  -- and exit, and reading a byte on each lap all keep a recorded range.
  for (path,root) in [
      ("surface/tests/count-iteration/full-word/source.vive","capture"),
      ("surface/tests/numeric/full-word/count-limit.vive","run"),
      ("core/tests/integration/ordered_loops/transfers.vive","decimal_window")] do
    let files ← Vive.Source.load ("../../" ++ path)
    let result ← IO.ofExcept (ViveProofs.Traversal.certify files root)
    if result.2.val.sum == 0 then throwError "{path}: no recorded range"

  -- Changing the first index in the source claim must invalidate the
  -- certificate even though the unchanged worker is well typed.
  let files ← Vive.Source.load "../../surface/spec/examples/count-iteration.vive"
  let t ← IO.ofExcept (ViveProofs.Surface.certify files "sum_before")
  let graph := t.selected.graph
  let q ← IO.ofExcept (graph.procedure "sum_before")
  let .ok (some (.value c)) := fileCatalog files t.input "sum_before" | throwError "missing source"
  let body ← IO.ofExcept (Values.translate c t.selected.selection.context graph q)
  let [loop] := body.checked.script.counts | throwError "expected one count loop"
  let range ← IO.ofExcept (Iteration.resolve body.checked.script loop)
  if (Iteration.certify {range with first := .lit 1} body.checked.source q.decl.slots.length).isOk then
    throwError "accepted the wrong initial index for sum_before"
