-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordSpan

open ViveProofs Libraries.WordSpan

run_cmd
  let s ← Supplied.Snapshot.loadSurface "../../surface/std/words.vive"
  for forwarding in [false,true] do
    let c ← IO.ofExcept (certifyModule s forwarding)
    IO.println s!"std.words: certified {c.forwarding.names.length} public functions (forwarding={forwarding})"
