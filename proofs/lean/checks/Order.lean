-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.Order

open ViveProofs Libraries.Order

run_cmd
  let s ← Supplied.Snapshot.loadSurface "../../surface/std/order.vive"
  for range in [(0,2^64-1), (-(2^63),2^63-1), (-11,29), (2^63+1,2^63+1)] do
    let c ← IO.ofExcept (certifyModule s range)
    IO.println s!"std.order: certified {c.forwarding.names.length} public functions on {range.1}..{range.2}"
