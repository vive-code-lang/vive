-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Traversal

open Vive.Compiler.Correspondence

private def soleRange (file name : String) : IO (Iteration.Range × Frame.Order.Program × Nat) := do
  let files ← Vive.Source.load file
  let t ← IO.ofExcept (ViveProofs.Surface.certify files name)
  let graph := t.selected.graph
  let q ← IO.ofExcept (graph.procedure name)
  let ctx := t.selected.selection.context
  let body ← match ← IO.ofExcept (fileCatalog files t.input name) with
    | some (.value c) => do pure (← IO.ofExcept (Values.translate c ctx graph q)).checked.source
    | some (.framed s) => do pure (← IO.ofExcept (Frame.translate s ctx graph q)).source
    | none => throw <| IO.userError s!"{file} has no retained source"
  let [loop] := body.script.counts | throw <| IO.userError s!"{name} should contain one range"
  let range ← IO.ofExcept (Iteration.resolve body.script loop)
  return (range,body,q.decl.slots.length)

run_cmd
  -- Reassigning the source endpoint, sharing a return across the body
  -- and exit, and reading a byte on each lap all keep a recorded range.
  for (path,root) in [
      ("surface/tests/count-iteration/full-word/source.vive","capture"),
      ("surface/tests/numeric/full-word/count-limit.vive","run"),
      ("core/tests/integration/ordered_loops/transfers.vive","decimal_window"),
      ("ports/defradb/natural_collection_metadata/json_tokens.vive","metadata_literal"),
      ("core/std/crc32_portable.vive","crc32_ieee_update_portable")] do
    let files ← Vive.Source.load ("../../" ++ path)
    let result ← IO.ofExcept (ViveProofs.Traversal.certify files root)
    if result.2.val.sum == 0 then throwError "{path}: no recorded range"

  let text := "places: word
fn total xs:span -> answer
  sum = 0
  for w in xs
    sum +%= w
  return sum"
  let path := (← IO.currentDir) / "words.vive"
  let snapshot ← Vive.Source.load path [(path.toString,text)]
  let spans ← IO.ofExcept (ViveProofs.Traversal.certify snapshot "total")
  if spans.2.val.sum == 0 then throwError "missing word span traversal"

  -- Changing the first index in the source claim must invalidate the
  -- certificate even though the unchanged worker is well typed.
  let (range,body,width) ← soleRange "../../surface/spec/examples/count-iteration.vive" "sum_before"
  if (Iteration.certify {range with first := .lit 1} body width).isOk then
    throwError "accepted the wrong initial index for sum_before"

  let file := "../../ports/defradb/natural_collection_metadata/json_tokens.vive"
  let (range,body,width) ← soleRange file "metadata_literal"
  let some row := range.row | throwError "expected a table row"
  -- Token 11 encodes the empty JSON array and its newline.
  unless row.contents 11 == some [91,93,10] && (row.contents 13).isNone do
    throwError "wrong row endpoints or contents"
  let declarations := body.script.literals
  let some raw := declarations[row.payload.name]? | throwError "missing authored rows"
  if row.issued (declarations.insert row.payload.name {raw with body := raw.body.reverse}) then
    throwError "accepted a reordered literal declaration"
  let wrong := {row with payload := {row.payload with words := #[0]}}
  if (Iteration.certify {range with row := some wrong} body width).isOk then
    throwError "accepted different table contents from the selected worker"
