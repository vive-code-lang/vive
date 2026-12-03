-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordVector

open ViveProofs Libraries.WordVector

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/vector.vive" "../../core/std/vector_transfer.vive"
  let cert ← IO.ofExcept (certifyModule files)
  IO.println s!"std.vector: certified {cert.forwarding.names.length} public functions"

  let swap : EditCertificate _ "swap_remove" .swapRemove := cert.checked (.edit .swapRemove)
  if (inspectErase swap.entry.translation .remove).isOk then
    throwError "swap-removal was certified as ordered removal"
