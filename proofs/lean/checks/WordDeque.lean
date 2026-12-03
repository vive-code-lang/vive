-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordDeque

open ViveProofs Libraries.WordDeque

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/deque.vive" "../../core/std/deque_into_iter.vive"
  let cert ← IO.ofExcept (certifyModule files)
  IO.println s!"std.deque: certified {cert.forwarding.names.length} public functions"

  let step : DrainCertificate _ "drain_next_back" (.next .back) := cert.checked (.drain (.next .back))
  if (inspectDrain step.entry.translation (.next .front)).isOk then
    throwError "the backward step was certified as reading the front"
