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
  for q in Pop.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectPop selected q
    IO.println s!"std.deque.{q.name}: consuming endpoint and exact remaining owner"
  for q in Into.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectInto selected q
    IO.println s!"std.deque.{q.name}: consuming endpoint and exact remaining owner"
  for q in Swap.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectSwap selected q
    IO.println s!"std.deque.{q.name}: logical exchange and optional endpoint removal"
  for q in Reserve.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectReserve selected q
    IO.println s!"std.deque.{q.name}: exact allocation and logical order through overlapping moves"
  for q in Insert.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectInsert selected q
    IO.println s!"std.deque.{q.name}: ordered placement by shifting the nearer end"
  discard <| IO.ofExcept <| select "remove" >>= Libraries.WordDeque.inspectRemove
  IO.println "std.deque.remove: complete S-LIBRARY-040 effect"
  for q in Rotate.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectRotate selected q
    IO.println s!"std.deque.{q.name}: exact cyclic order and shorter-side movement"
  discard <| IO.ofExcept <| select "make_contiguous" >>= Libraries.WordDeque.inspectContiguous
  IO.println "std.deque.make_contiguous: complete S-LIBRARY-041 effect"
  for q in Resize.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordDeque.inspectResize selected q
    IO.println s!"std.deque.{q.name}: exact prefix, repeated suffix and refusal effects"
