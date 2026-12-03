-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries
import ViveProofs.Specification

/-! Read the maintained source, select the actual provider and check
    the declaration and functional certificate of each public query. -/
open ViveProofs Vive.Core.Reference.Library.Search

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/search.vive" "../../core/std/search.vive"
  let check ← IO.ofExcept (Libraries.Search.certifyModule files)
  for member in Libraries.Search.spec.operations do
    let query := member.query
    let cert : Libraries.Search.Certificate files _ _ := check.checked member
    IO.println s!"std.search.{query.name}: at most {cert.direct.steps} Reference instructions"
  -- Both bounds have the same scalar signature. A mismatched query
  -- must be distinguished through its selected behavior.
  if (Libraries.Search.certify files "lower" (.bound .upper)).isOk then
    throwError "the lower bound was certified as an upper bound"

  -- The maintained client calls a second module with a checked window.
  let overlay := Std.HashMap.ofList [("std/search.vive", ← IO.FS.readFile "../../surface/std/search.vive")]
  let window ← Supplied.Snapshot.load "../../surface/tests/stdlib/search/client.vive"
    "../../core/std/search.vive" overlay
  discard <| IO.ofExcept (Specification.certifyClient window "window")
  let cert ← IO.ofExcept (Libraries.Search.certifyWindow window "window" .bounds)
  IO.println s!"search_client.window: at most {cert.worker.steps} Reference instructions"
  if (Libraries.Search.certifyWindow window "window" .bounds [.parent,.last,.first,.key]).isOk then
    throwError "the window was certified with exchanged endpoints"

run_cmd
  let bytes ← Supplied.Snapshot.load "../../surface/std/bytes.vive" "../../core/std/byte_order.vive"
  discard <| IO.ofExcept (Libraries.Bytes.certifyModule bytes)
  IO.println "std.bytes.fill, reverse, compare and equal: certified exact byte effects"
