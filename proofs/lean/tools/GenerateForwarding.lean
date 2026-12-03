-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Libraries.Forwarding

/-! Generate one client for each captured library declaration set. The
    census archives this source for all subsequent compiler revisions. -/
open ViveProofs Lean

private def client (path : String) : IO Json := do
  let graph ← Vive.Surface.ModuleGraph.load path
  let declarations ← IO.ofExcept (Libraries.Forwarding.parse (Supplied.Snapshot.ofGraph {} graph))
  return Json.mkObj [
    ("source", toJson declarations.source),
    ("names", toJson declarations.names),
    ("label", toJson declarations.importLabel),
    ("scoped", toJson declarations.scopedNames),
    ("numericDomains", toJson declarations.numericDomains)]

def main (paths : List String) : IO Unit := do
  for path in paths do
    let result ← try client path catch e => pure (Json.mkObj [("error", toJson e.toString)])
    IO.println result.compress
