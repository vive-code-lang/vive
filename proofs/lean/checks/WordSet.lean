-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Libraries.WordSet

open ViveProofs Libraries.WordSet

run_cmd
  let files ← Supplied.Snapshot.load "../../surface/std/hashset.vive" "../../core/std/owned_hash_set.vive"
  let c ← IO.ofExcept (certifyModule files)
  IO.println s!"std.hashset: certified {c.forwarding.names.length} public functions"
