-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordDeque

open ViveProofs Vive.Core.Reference.Library.WordDeque

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/deque.vive" "../../core/std/deque_into_iter.vive"
  let f ← IO.ofExcept (Libraries.Forwarding.parse files)
  let select ← IO.ofExcept (Supplied.prepare f.client)
  for q in Read.Query.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectRead selected q
    IO.println s!"std.deque.{q.name}: logical ring read"
  discard <| IO.ofExcept <| select "init" >>= Libraries.WordDeque.inspectInit
  IO.println "std.deque.init: minimum legal initial capacity"
  for q in Acquire.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectAcquire selected q
    IO.println s!"std.deque.{q.name}: anchored interval semantics"
  for q in Iter.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectIter selected q
    IO.println s!"std.deque.{q.name}: anchored interval semantics"
