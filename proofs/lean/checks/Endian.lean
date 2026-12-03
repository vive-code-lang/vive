-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.Endian

open ViveProofs Libraries.Endian

run_cmd
  for f in Vive.Core.Reference.Library.Endian.Format.all do
    let s ← Supplied.Snapshot.loadSurface ("../../surface/std/" ++ f.name ++ ".vive")
    for forwarding in [false,true] do
      let c ← IO.ofExcept (certifyModule s f forwarding)
      IO.println s!"std.{f.name}: certified {c.forwarding.names.length} public functions (forwarding={forwarding})"
