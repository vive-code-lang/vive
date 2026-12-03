-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.UTF8

open ViveProofs Libraries.UTF8

run_cmd
  let s ← Supplied.Snapshot.load "../../surface/std/utf8.vive" "../../core/std/utf8.vive"
  for forwarding in [false,true] do
    let c ← IO.ofExcept (certifyModule s forwarding)
    IO.println s!"std.utf8: certified {c.forwarding.names.length} public functions (forwarding={forwarding})"
