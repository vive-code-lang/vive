-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Packages.Codec.Text.Pipeline
import ViveProofs.Packages.Codec.Memo.Pipeline
import ViveProofs.Packages.Codec.Recovery.Edits

open Vive.Compiler.Package
open ViveProofs.Packages.Codec.Text

-- Read the two files written by the planner. Substitute the original
-- part text at each index, as the package driver does before rendering.
private def documents (plan : LinkPlan) : IO (List String) := IO.FS.withTempDir fun dir => do
  let path := (dir / "plan").toString
  discard <| publishPlan path plan
  let parts ← IO.FS.lines (path ++ ".parts")
  let headers ← IO.FS.lines (path ++ ".recipes")
  let array := fun (newline : String) (refs : Lean.Json) => do
    let ids : List Nat ← IO.ofExcept (Lean.fromJson? refs)
    let values ← ids.mapM fun i => do
      let some part := parts[i]? | throw (IO.userError "missing recipe part")
      return part
    return "[" ++ newline ++ String.intercalate ("," ++ newline) values ++ newline ++ "]"
  headers.toList.mapM fun text => do
    let row ← IO.ofExcept (Lean.Json.parse text)
    let [.str header,records,bodies] := (← IO.ofExcept row.getArr?).toList
      | throw (IO.userError "invalid recipe header")
    return header.dropRight 1 ++ ",\"records\":" ++ (← array "" records) ++ ",\"bodies\":" ++ (← array "\n" bodies) ++ "}"

-- Pass the library through its archive writer before admitting the client.
-- Re-plan from the captured package texts and inspect the expanded documents.
run_cmd
  let dir := "../../core/tests/integration/packages"
  let wire ← admitSources {identity := "wire", directory := dir ++ "/wire", sources := ["lib.vive"]} [] []
  let loaded ← IO.ofExcept (emitted archive wire.product.image)
  let client ← admitSources {
    identity := "direct", directory := dir ++ "/direct", sources := ["client.vive"]
    dependencyNames := some [("wire","wire")]
    logicalImports := some (wire.sources.scope.modules.values.map (·.publish))}
    [loaded.value] []
  let inputs := [loaded.value,client.product.image].map fun x => (Lean.toJson x).compress
  let entry := Vive.Surface.Package.memberName "direct" "" "direct_read"
  let request : LinkRequest := {
    packages := ["wire","direct"],
    exports := [{name := entry, symbol := "vive_direct_read"}, {name := entry, symbol := "vive_alias_read"}]}
  let plan ← IO.ofExcept (Files.applyTo LinkRequest.compile request inputs)
  let rows ← documents plan
  discard <| IO.ofExcept (Files.inspectPlan request inputs rows)

  -- The second alias changes one instruction under the same worker name.
  let first :: r :: rs := plan.units | throwError "expected two direct_read aliases"
  let b :: bs := r.bodies | throwError "expected a direct_read worker"
  let changed := {r with bodies := {b with code := #[.fault]} :: bs}
  let altered ← documents {plan with units := first::changed::rs}
  if (Files.inspectPlan request inputs altered).isOk then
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
