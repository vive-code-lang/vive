-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Package.Load
import ViveProofs.Packages.Refinements.Public

open Vive.Core
open Vive.Compiler.Package (SourceRequest admitSources link)
open ViveProofs.Packages.Refinements

run_cmd
  let name := "task_projection"
  let req : SourceRequest := {
    identity := name ++ "@1", directory := "../../surface/tests/package-interop/task-projection",
    sources := [], logicalModules := some [{name, «interface» := some "api.vive", surface := some ["policy.vive"]}] }
  let package ← admitSources req [] []
  let graph ← IO.ofExcept (link [package.product.image])
  let rules := Std.HashMap.ofList (package.sources.rules.map fun r => (r.name,r))
  let some split := package.sources.rules.find? (·.split) | throwError "missing split choice"
  discard <| IO.ofExcept (certify graph split.name rules)
  let some q := graph.findProc? split.name | throwError "missing choice body"

  -- The entry contract ends at 63. A comparison at 62 lets the
  -- last valid input reach the otherwise excluded fault.
  let body := fun cap => q.withCode #[.step (.cmp .le (.reg 0) (.lit cap)) 1 3,
                                      .step (.set 1 (.reg 0)) 2 2, .ret true, .fault]
  let check := fun cap => validateSafe {graph with procs := [{body cap with excludesExplicitFault := true}]} rules
  discard <| IO.ofExcept (check 63)
  if (check 62).isOk then throwError "accepted a reachable fault in a split implementation"

  -- A false SSA alias at the return would lend the input's range
  -- to a physical output written with an out-of-domain literal.
  let out := q.withCode #[.step (.set 1 (.lit 64)) 1 1, .ret true]
  let g := out.graph
  let values := g.values.record 1 1 (.input 0)
  let altered := {out with graph := SSA.Graph.ofSites g.sites g.heads g.parameters values g.calls g.fixedInputs}
  if (validateProgram {graph with procs := [altered]} rules).isOk then
    throwError "accepted a stale source range after an out-of-domain write"
