-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import Vive.Compiler.Package.Load
import ViveProofs.Packages.Slice
import ViveProofs.Cost.Materialization.Templates
import ViveProofs.Examples
import ViveProofs.Expressions
import ViveProofs.Grammar

/-! Read maintained examples anew on each audit. The readers produce
    certificates for these snapshots. The kernel checks the theorems
    about every snapshot for which a reader returns a certificate. -/
open ViveProofs
open Vive.Surface.Package (memberName)

run_cmd discard <| IO.ofExcept Cost.Materialization.Library.certify

run_cmd
  let ebnf ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let files ← Vive.Source.load "../../surface/spec/examples/checked-division.vive"
  let division ← IO.ofExcept (Examples.Division.certify files)
  discard <| IO.ofExcept (Expressions.fromExpression division.quotient.cert.translation)
  discard <| IO.ofExcept (Expressions.fromExpression division.remainder.cert.translation)
  discard <| IO.ofExcept (Grammar.certifyFile ebnf files "quotient")
  let [(_, text)] := files.texts | throwError "expected a standalone division module"
  discard <| IO.ofExcept (Specification.certifyText text "remainder")

  -- The framed closure and the indented callback use their defining files.
  for (path, entry) in [("callable/closure.vive", "sum"), ("foreign_callback/typed.vive", "weighted")] do
    let sources ← Vive.Source.load ("../../core/tests/integration/" ++ path)
    discard <| IO.ofExcept (Grammar.certifyFile ebnf sources entry)

  let guards := "pub fn boolean(a b:bool):bool => !a || a == b"
  discard <| IO.ofExcept (Specification.certifyText guards "boolean")

  -- A caller has a local body whose proof can assume a provider contract.
  let hosted ← Vive.Source.load "../../core/spec/examples/foreign-record-result.vive"
  discard <| IO.ofExcept (Specification.certify hosted "count")
  if (Specification.certify hosted "read").isOk then
    throwError "the foreign declaration 'read' has no local body to certify"

  -- In-place hashing snapshots the slot named by the admitted key operation.
  let keys ← Vive.Source.load "../../core/bench/derived-keys/keys.vive"
  discard <| IO.ofExcept (Specification.certify keys "word_alias")

  -- Editing a sparse bucket replays the generated callback on the resident.
  let sparse ← Vive.Source.load "../../core/tests/integration/objects/storage.vive"
  discard <| IO.ofExcept (Specification.certify sparse "edit_entry")

  -- The split view writes two disjoint ranges and rejoins before release.
  let split ← Vive.Source.load "../../core/examples/split-view.vive"
  discard <| IO.ofExcept (Specification.certify split "main")

  -- Workers lend the pool, fill reserved cells, then recover its payloads.
  let pools ← Vive.Source.load "../../core/std/tests/sync/destinations.vive"
  discard <| IO.ofExcept (Specification.certify pools "scatter")
  let tasks ← Vive.Source.load "../../core/std/tests/sync/tasks.vive"
  discard <| IO.ofExcept (Specification.certify tasks "grouped")

-- The client calls a byte reader and a generic copier from its dependency.
open Vive.Compiler.Package in
run_cmd
  let dir := "../../core/tests/integration/packages"
  let wire ← admitSources {identity := "wire", directory := dir ++ "/wire", sources := ["lib.vive"]} [] []
  let some worker := wire.product.image.members.find? (·.body.isSome)
    | throwError "the wire fixture requires a retained worker"
  let alias := {worker with signature := {worker.signature with name := "wire_alias"}}
  if (link [{wire.product.image with members := [worker,alias]}]).isOk then
    throwError "two distinct signatures installed the same retained worker"
  let client ← admitSources {
    identity := "direct", directory := dir ++ "/direct", sources := ["client.vive"]
    dependencyNames := some [("wire","wire")]
    logicalImports := some (wire.sources.scope.modules.values.map (·.publish))}
    [wire.product.image] []
  let sources := [wire, client]
  discard <| IO.ofExcept (Specification.certifyPackage (sources.map (·.product.image)) sources (memberName "direct" "" "direct_read"))

-- Both copies agree on the exact word implementation. They disagree
-- about the default needed by the nominal Stamp call.
open Vive.Compiler.Package in
run_cmd
  let lib ← admitSources {
    identity := "scores"
    directory := "../../core/bench/static-methods"
    sources := ["default_client.vive","default.vive"]} [] []
  let original := lib.product.image
  let score := memberName "scores" "" "score"
  let some row := original.methods.lookup score | throwError "missing generic score"
  let changed := {original with methods := [(score,{row with hasDefault := false})]}
  for copies in [[original,changed],[changed,original]] do
    if (link copies).isOk then throwError "conflicting defaults linked for score"

open Vive.Compiler.Package in
private def sourceUnit (id text : String) (deps : List (String × Admitted) := []) :
    IO Admitted := do
  let file := "lib.vive"
  let dir := "../../core/tests/integration/packages/wire"
  let path := (← IO.FS.realPath (dir ++ "/" ++ file)).toString
  admitSources {
    identity := id, directory := dir, sources := [file]
    logicalImports := some (deps.flatMap fun (_,u) => u.sources.scope.modules.values.map (·.publish))
    dependencyNames := some (deps.map fun (name,_) => (name,name))}
    (deps.map (·.2.product.image)) [] (some (.ofList [(path,text)]))

-- A source method may share its spelling with a native object name.
open Vive.Compiler.Package in
run_cmd
  let code := "pub proc leaf in out?:word ok out err -\n  set out 7\n  return ok\nend\n" ++
    "pub proc root in out?:word ok out err -\n  call leaf out ?\n  return ok\nend\n"
  let g ← IO.ofExcept (link [(← sourceUnit "sample" code).product.image])
  let root := memberName "sample" "" "root"
  let name := memberName "sample" "" "leaf"
  let leaf ← IO.ofExcept (g.procedure name)
  let symbol := workerSymbol g.records leaf ⟨name,[]⟩
  let unit ← sourceUnit "sample" (code ++ s!"pub method {symbol}<T> in out?:word ok out err -\n")
  let p := unit.product.image
  let req : LinkRequest := {
    packages := []
    exports := [{name := root, symbol := "entry"},{name := name, symbol := "helper", host := false}] }
  let full ← IO.ofExcept (req.compile [p])
  let slice := Packages.Slice.selection req.exports full [symbol]
  let worker := {req with selection := some {slice with roots := [name]}}
  let built ← IO.ofExcept (worker.compile [p])
  unless built.units.map (·.symbol) == [symbol] do throwError "slicing the helper also emitted the host"
  let missing := {slice with roots := [], boundaries := [], selected := ["entry"]}
  let skipped := {req with exports := req.exports.take 1, selection := some missing}
  if (skipped.compile [p]).isOk then throwError "a host was emitted with an absent source worker"

-- The same caller is compiled along two paths in a dependency diamond.
open Vive.Compiler.Package in
run_cmd
  let a ← sourceUnit "left" "pub extern c proc foo = first in out?:word ok out err -\n"
  let b ← sourceUnit "right" "pub extern c proc bar = second in out?:word ok out err -\n"
  let code := "import left (foo)\nimport right (bar)\npub proc both in out?:word ok out err -\n  locals x:word\n  call foo x ?\n  drop x\n  call bar out ?\n  return ok\nend\n"
  let left ← sourceUnit "caller" code [("left",a),("right",b)]
  let right ← sourceUnit "caller" code [("right",b),("left",a)]
  let left := left.product.image
  let right := right.product.image
  unless left.members.map (·.abi.grants) == right.members.map (·.abi.grants) do
    throwError "dependency order changed the published grants"
  let previous := right.members.map fun (m : Member) => {m with abi := {m.abi with grants := m.abi.grants.reverse}}
  discard <| IO.ofExcept (link [left,{right with members := previous},a.product.image,b.product.image])

-- The private callee of root has the same spelling as another public entry.
open Vive.Compiler.Package in
run_cmd
  let leaf := "proc aux in out?:word ok out err -\n  set out 7\n  return ok\nend\n"
  let root := "pub proc root in out?:word ok out err -\n  call aux out ?\n  return ok\nend\n"
  let other ← sourceUnit "other" ("pub " ++ leaf.replace "7" "8")
  let unit ← sourceUnit "local" (leaf ++ root) [("other",other)]
  let p ← IO.ofExcept (link [unit.product.image,other.product.image])
  let name := memberName "local" "" "root"
  for roots in [[name],[name, memberName "other" "" "aux"]] do
    let w ← IO.ofExcept (Workers.prepare p roots [] {})
    let q := w.byName[w.root name]!
    unless Vive.Source.Targets.ofInstruction q.decl.body[0]!.content == calls q do
      throwError "the retained call operand differs from the resolved callee"
