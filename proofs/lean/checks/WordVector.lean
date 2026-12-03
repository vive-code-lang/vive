-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordVector

open ViveProofs Vive.Core.Reference.Library.WordVector

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/vector.vive" "../../core/std/vector_transfer.vive"
  let f ← IO.ofExcept (Libraries.Forwarding.parse files)
  let select ← IO.ofExcept (Supplied.prepare f.client)
  for q in Read.Query.all do
    let cert ← IO.ofExcept <| select q.name >>= fun selected => Libraries.WordVector.inspectRead selected q
    IO.println s!"std.vector.{q.name}: {cert.worker.worker.cost.fixed} + {cert.worker.worker.cost.rate} per earlier word"
  for q in Edit.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordVector.inspectEdit selected q
    IO.println s!"std.vector.{q.name}: exact owner and payload"
  discard <| IO.ofExcept <| select "init" >>= Libraries.WordVector.inspectInit
  IO.println "std.vector.init: exact allocation decision and owner"
  for q in Capacity.Operation.public do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordVector.inspectCapacity selected q
    IO.println s!"std.vector.{q.name}: exact capacity and allocation history"
  for q in Insert.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordVector.inspectInsert selected q
    IO.println s!"std.vector.{q.name}: ordered insertion and exact growth"
  for q in Erase.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordVector.inspectErase selected q
    IO.println s!"std.vector.{q.name}: ordered compaction in the original backing"
  for q in Transfer.Operation.all do
    discard <| IO.ofExcept <| select q.name >>= fun selected => Libraries.WordVector.inspectTransfer selected q
    IO.println s!"std.vector.{q.name}: ordered suffix transfer and both owners"
  discard <| IO.ofExcept <| select "resize" >>= Libraries.WordVector.inspectResize
  IO.println "std.vector.resize: exact prefix and requested fill"
