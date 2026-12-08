-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Packages.Slice
import ViveProofs.Cost.Materialization.Templates
import ViveProofs.Examples
import ViveProofs.Expressions
import ViveProofs.Grammar
import ViveProofs.Parser.Declarations.Source

/-! Read maintained examples anew on each audit. The readers produce
    certificates for these snapshots. The kernel checks the theorems
    about every snapshot for which a reader returns a certificate. -/
open ViveProofs

run_cmd discard <| IO.ofExcept Cost.Materialization.Library.certify

private def grammarCases : IO (Array System.FilePath) := do
  let root : System.FilePath := "../.."
  let mut files := #[]
  for f in ← System.FilePath.readDir (root / "surface/spec/examples") do
    if f.path.extension == some "vive" then files := files.push f.path
  let manifest ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile (root / "docs/spec/compatibility.json")))
  for fixture in ← IO.ofExcept (manifest.getObjValAs? (Array Lean.Json) "fixtures") do
    if (fixture.getObjValAs? Bool "grammar").toOption == some true then
      files := files.push (root / (← IO.ofExcept (fixture.getObjValAs? String "path")))
  return files

run_cmd
  let ebnf ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let rules := (← IO.ofExcept (Grammar.readEdition ebnf)).rules
  discard <| IO.ofExcept (Parser.Declarations.checkProgramRules rules)
  let cases ← grammarCases
  for path in cases do
    discard <| IO.ofExcept (Grammar.recognize rules "program" path.toString (← IO.FS.readFile path))
  IO.println s!"Checked Surface syntax for {cases.size} sources using {rules.length} EBNF productions."

  let files ← Vive.Source.load "../../surface/spec/examples/checked-division.vive"
  let division ← IO.ofExcept (Examples.Division.certify files)
  discard <| IO.ofExcept (Expressions.fromExpression division.quotient.cert.translation)
  discard <| IO.ofExcept (Expressions.fromExpression division.remainder.cert.translation)
  discard <| IO.ofExcept (Grammar.certifyFile ebnf files "quotient")
  let [(_, text)] := files.texts | throwError "expected a standalone division module"
  discard <| IO.ofExcept (Grammar.certifyBrace ebnf text "remainder")

  -- The framed closure and the indented callback use their defining files.
  for (path, entry) in [("callable/closure.vive", "sum"), ("foreign_callback/typed.vive", "weighted")] do
    let sources ← Vive.Source.load ("../../core/tests/integration/" ++ path)
    discard <| IO.ofExcept (Grammar.certifyFile ebnf sources entry)

  let guards ← Vive.Source.load "../../surface/tests/programs/scalars.vive"
  discard <| IO.ofExcept (Expressions.Boolean.certifyFile guards "boolean")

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
  let client ← admitSources {identity := "direct", directory := dir ++ "/direct", sources := ["client.vive"]}
    [wire.product.image] []
  let sources := [wire, client]
  discard <| IO.ofExcept (Specification.certifyPackage (sources.map (·.product.image)) sources "direct_read")

-- Both copies agree on the exact word implementation. They disagree
-- about the default needed by the nominal Stamp call.
open Vive.Compiler.Package in
run_cmd
  let lib ← admitSources {
    identity := "scores"
    directory := "../../core/bench/static-methods"
    sources := ["default_client.vive","default.vive"]} [] []
  let original := lib.product.image
  let some row := original.methods.lookup "score" | throwError "missing generic score"
  let changed := {original with methods := [("score",{row with hasDefault := false})]}
  for copies in [[original,changed],[changed,original]] do
    if (link copies).isOk then throwError "conflicting defaults linked for score"

open Vive.Compiler.Package in
private def sourceImage (id text : String) (deps : List Vive.Compiler.Package.Unit := []) :
    IO Vive.Compiler.Package.Unit := do
  let file := "lib.vive"
  let dir := "../../core/tests/integration/packages/wire"
  let path := (← IO.FS.realPath (dir ++ "/" ++ file)).toString
  let unit ← admitSources {identity := id, directory := dir, sources := [file]} deps [] (some (.ofList [(path,text)]))
  return unit.product.image

-- A source method may share its spelling with a native object name.
open Vive.Compiler.Package in
run_cmd
  let code := "proc leaf in out?:word ok out err -\n  set out 7\n  return ok\nend\n" ++
    "proc root in out?:word ok out err -\n  call leaf out ?\n  return ok\nend\n"
  let g ← IO.ofExcept (link [← sourceImage "sample" code])
  let leaf ← IO.ofExcept (g.procedure "leaf")
  let symbol := workerSymbol g.records leaf ⟨"leaf",[]⟩
  let p ← sourceImage "sample" (code ++ s!"method {symbol}<T> in out?:word ok out err -\n")
  let req : LinkRequest := {
    packages := []
    exports := [{name := "root", symbol := "entry"},{name := "leaf", symbol := "helper", host := false}] }
  let full ← IO.ofExcept (req.compile [p])
  let slice := Packages.Slice.selection req.exports full [symbol]
  let worker := {req with selection := some {slice with roots := ["leaf"]}}
  let built ← IO.ofExcept (worker.compile [p])
  unless built.units.map (·.symbol) == [symbol] do throwError "slicing the helper also emitted the host"
  let missing := {slice with roots := [], boundaries := [], selected := ["entry"]}
  let skipped := {req with exports := req.exports.take 1, selection := some missing}
  if (skipped.compile [p]).isOk then throwError "a host was emitted with an absent source worker"

-- The same caller is compiled along two paths in a dependency diamond.
open Vive.Compiler.Package in
run_cmd
  let a ← sourceImage "left" "foreign trusted nounwind proc foo c first in out?:word ok out err -\n"
  let b ← sourceImage "right" "foreign trusted nounwind proc bar c second in out?:word ok out err -\n"
  let code := "proc both in out?:word ok out err -\n  locals x:word\n  call foo x ?\n  drop x\n  call bar out ?\n  return ok\nend\n"
  let left ← sourceImage "caller" code [a,b]
  let right ← sourceImage "caller" code [b,a]
  unless left.members.map (·.abi.grants) == right.members.map (·.abi.grants) do
    throwError "dependency order changed the published grants"
  let previous := right.members.map fun (m : Member) => {m with abi := {m.abi with grants := m.abi.grants.reverse}}
  discard <| IO.ofExcept (link [left,{right with members := previous},a,b])

-- The private callee of root has the same spelling as another public entry.
open Vive.Compiler.Package in
run_cmd
  let leaf := "proc aux in out?:word ok out err -\n  set out 7\n  return ok\nend\n"
  let root := "proc root in out?:word ok out err -\n  call aux out ?\n  return ok\nend\n"
  let other ← sourceImage "other" (leaf.replace "7" "8")
  let unit ← sourceImage "local" ("private " ++ leaf ++ root) [other]
  let p ← IO.ofExcept (link [unit,other])
  for roots in [["root"],["root","aux"]] do
    let w ← IO.ofExcept (Workers.prepare p roots [] {})
    let q := w.byName[w.root "root"]!
    unless Vive.Source.Targets.ofInstruction q.decl.body[0]!.content == calls q do
      throwError "the retained call operand differs from the resolved callee"
