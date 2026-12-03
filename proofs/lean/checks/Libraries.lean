-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries

/-! Read the maintained source, select the actual provider and check
    the declaration and functional certificate of each public query. -/
open ViveProofs Vive.Core.Reference.Library.Search

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/search.vive" "../../core/std/search.vive"
  for query in [Query.bound .lower, .bound .upper, .find, .bounds] do
    let cert ← IO.ofExcept (Libraries.Search.certify files query.name query)
    IO.println s!"std.search.{query.name}: at most {cert.direct.steps} Reference instructions"
  -- Both bounds have the same scalar signature. A mismatched query
  -- must be distinguished through its selected behavior.
  if (Libraries.Search.certify files "lower" (.bound .upper)).isOk then
    throwError "the lower bound was certified as an upper bound"
