-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Pipeline

open Vive.Compiler.Package
open ViveProofs.Packages.Codec.Text

-- Pass the library through its archive writer before admitting the client.
-- Re-plan from the captured package texts and inspect the recipe file lines.
run_cmd
  let dir := "../../core/tests/integration/packages"
  let wire ← admitSources {identity := "wire", directory := dir ++ "/wire", sources := ["lib.vive"]} [] []
  let loaded ← IO.ofExcept (emitted archive wire.product.image)
  let client ← admitSources {identity := "direct", directory := dir ++ "/direct", sources := ["client.vive"]}
    [loaded.value] []
  let inputs := [loaded.value,client.product.image].map fun x => (Lean.toJson x).compress
  let request : LinkRequest := {
    packages := ["wire","direct"], exports := [{name := "direct_read", symbol := "direct_read"}]}
  let plan ← IO.ofExcept (Files.applyTo LinkRequest.compile request inputs)
  let rows := Files.lines plan.units
  discard <| IO.ofExcept (Files.inspectPlan request inputs rows)

  -- Replacing a physical instruction leaves the public header intact.
  let r :: rs := plan.units | throwError "expected a direct_read recipe"
  let b :: bs := r.bodies | throwError "expected a direct_read worker"
  let changed := {r with bodies := {b with code := #[.fault]} :: bs}
  if (Files.inspectPlan request inputs (Files.lines (changed::rs))).isOk then
    throwError "accepted a different worker with the same package header"
