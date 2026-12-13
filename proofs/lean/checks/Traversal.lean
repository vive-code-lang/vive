-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Traversal

open Vive.Compiler.Correspondence

private def soleRange (files : Vive.Source.Files) (name : String) : IO (Iteration.Range × Frame.Order.Program × Nat) := do
  let t ← IO.ofExcept (ViveProofs.Surface.certify files name)
  let graph := t.selected.graph
  let q ← IO.ofExcept (graph.procedure name)
  let ctx := t.selected.selection.context
  let some (.framed s) ← IO.ofExcept (fileCatalog files t.input name)
    | throw <| IO.userError s!"{name} has no retained source"
  let body := (← IO.ofExcept (Frame.translate s ctx graph q)).source
  let [loop] := body.script.counts | throw <| IO.userError s!"{name} should contain one range"
  let range ← IO.ofExcept (Iteration.resolve body.script loop)
  return (range,body,q.decl.slots.length)

run_cmd
  for (path,root) in [
      ("core/tests/integration/ordered_loops/transfers.vive","decimal_window"),
      ("core/tests/integration/source_forms/table_rows/caller.vive","caller"),
      ("core/std/crc32_portable.vive","crc32_ieee_update_portable")] do
    let files ← Vive.Source.load ("../../" ++ path)
    let result ← IO.ofExcept (ViveProofs.Traversal.certify files root)
    if result.2.val.sum == 0 then throwError "{path}: no recorded range"

  -- Keep an overwritten endpoint, a shared return and a word delivery
  -- as separate source sites.
  let text := "pub fn capture(n:word):word
  limit := n
  seen := 0
  for i in ..=limit
    limit = 0
    seen += 1
    if seen == 3 break
  return seen

pub fn shared(n:word):word
  for i in ..n
    return 0
  return 0

pub fn total(xs:span):word
  sum := 0
  for w in xs
    sum +%= w
  return sum"
  let path := (← IO.currentDir) / "words.vive"
  let snapshot ← Vive.Source.load path [(path.toString,text)]
  for root in ["capture","shared","total"] do
    let result ← IO.ofExcept (ViveProofs.Traversal.certify snapshot root)
    unless result.2.val.sum == 1 do throwError "{root}: missing range"

  let (range,body,width) ← soleRange snapshot "capture"
  for wrong in [{range with first := .lit 1}, {range with inclusive := false}] do
    if (Iteration.certify wrong body width).isOk then throwError "accepted incorrect bounds for capture"

  let file := "../../core/tests/integration/source_forms/table_rows/caller.vive"
  -- Specialization gives the helpers and their table workers private symbols.
  let dir ← IO.FS.realPath "../../core/tests/integration/source_forms/table_rows"
  let path := dir / "generic.vive"
  let text := "import caller (caller)
fn pass<T>(x:T):T => x
pub fn wrapped(index:word) -> seen total byte:word
  key := pass<word>(index)?
  return caller(key)?"
  let named ← Vive.Source.load path [(path.toString,text)]
  let visits ← IO.ofExcept (ViveProofs.Traversal.certify named "wrapped")
  unless visits.2.val.sum == 2 do throwError "missing specialized table rows"

  let (range,body,width) ← soleRange (← Vive.Source.load file) "caller"
  let some row := range.row | throwError "expected a table row"
  -- The empty row lies between "x" and "ab".
  unless row.contents 1 == some [] && row.contents 2 == some [97,98] && (row.contents 3).isNone do
    throwError "wrong row endpoints or contents"
  let declarations := body.script.literals
  let some raw := declarations[row.payload.name]? | throwError "missing authored rows"
  if row.issued (declarations.insert row.payload.name {raw with body := raw.body.reverse}) then
    throwError "accepted a reordered literal declaration"
  let wrong := {row with payload := {row.payload with words := #[0]}}
  if (Iteration.certify {range with delivery := .row wrong} body width).isOk then
    throwError "accepted different table contents from the selected worker"
