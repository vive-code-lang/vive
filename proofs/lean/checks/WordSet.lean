-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordSet

open ViveProofs Libraries.WordSet

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/hashset.vive" "../../core/std/owned_hash_set.vive"
  let f ← IO.ofExcept (Libraries.Forwarding.parse files)
  let select ← IO.ofExcept (Supplied.prepare f.client)
  discard <| IO.ofExcept (inspectClear (← IO.ofExcept (select "clear")))
  discard <| IO.ofExcept (inspectInit (← IO.ofExcept (select "init")))
  for q in Vive.Core.Reference.Library.WordSet.Read.Query.all do
    let t ← IO.ofExcept (select q.name)
    discard <| IO.ofExcept (inspectRead t q)
    IO.println s!"std.hashset.{q.name} certified"
