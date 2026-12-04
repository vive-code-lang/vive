-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Pipeline
import ViveProofs.Packages.Codec.Memo.Pipeline
import ViveProofs.Packages.Codec.Recovery.Edits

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

-- A two-byte read splits both a code point and the first CR/LF pair.
run_cmd
  let rows ← IO.FS.withTempDir fun dir => do
    let path := dir / "memo"
    IO.FS.writeFile path "xα\r\n\n界\r"
    IO.FS.withFile path .read fun h => MemoFile.readChunks (h.read 2)
  unless rows == #["xα","","界\r"] do throwError "changed a memo line at a chunk boundary"

-- Restore the library from the two-line memo and its previous body store.
-- A stale worker with the right name must fail the omission check.
open ViveProofs.Packages.Codec in
run_cmd
  let r : AdmissionRequest := {
    identity := "wire", directory := "../../core/tests/integration/packages/wire",
    sources := ["lib.vive"], reuseBodies := some true}
  let cold ← admitSources r.toSourceRequest [] []
  let prior := Memo.publication cold.product {} true
  let text := String.intercalate "\r\n" (Memo.lines prior)
  let lines := MemoFile.splitLines text
  let saved ← IO.ofExcept (Memo.certify cold.product.cache lines)
  if (MemoFile.read lines.pop).isOk then throwError "accepted a frame without a key"
  let warm ← admitSources r.toSourceRequest [] saved.contents.previous.toList
  let rows := Memo.publication warm.product saved.contents true
  discard <| IO.ofExcept (Recovery.inspect r.toSourceRequest [] saved.contents warm true)
  for row in rows do
    if row.header.omitBody then
      let (n,worker) ← IO.ofExcept (Recovery.materialize row.header.text row.entry.2.key.encode)
      unless Lean.toJson (some worker) == Lean.toJson (Memo.priorBody cold.product.image n) do
        throwError "memo lines give the wrong retained worker for {n}"
  let name :: _ := Memo.omissions rows | throwError "expected a cached wire body"
  unless Memo.reusable cold.product.image rows do throwError "wire package lost a retained body"
  let alter : Member → Member := fun m =>
    if m.signature.name == name then {m with body := m.body.map fun b => {b with code := #[.fault]}} else m
  let changed := {cold.product.image with members := cold.product.image.members.map alter}
  if Memo.reusable changed rows then throwError "accepted a stale cached body under {name}"
