-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Examples
import ViveProofs.Expressions
import ViveProofs.Grammar

/-! Read maintained examples anew on each audit. The readers produce
    certificates for these snapshots. The kernel checks the theorems
    about every snapshot for which a reader returns a certificate. -/
open ViveProofs

run_cmd
  let ebnf ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let rules ← IO.ofExcept (Grammar.read ebnf)
  let mut checked := 0
  for exampleFile in ← System.FilePath.readDir "../../surface/spec/examples" do
    if exampleFile.path.extension == some "vive" then
      let text ← IO.FS.readFile exampleFile.path
      discard <| IO.ofExcept (Grammar.recognize rules "program" exampleFile.path.toString text)
      checked := checked + 1
  IO.println s!"Checked Surface syntax for {checked} examples using {rules.length} EBNF productions."

  let files ← Vive.Source.load "../../surface/spec/examples/checked-division.vive"
  let division ← IO.ofExcept (Examples.Division.certify files)
  discard <| IO.ofExcept (Expressions.fromExpression division.quotient.cert.translation)
  discard <| IO.ofExcept (Expressions.fromExpression division.remainder.cert.translation)
  discard <| IO.ofExcept (Specification.certify files "quotient")
  let [(_, text)] := files.texts | throwError "expected a standalone division module"
  discard <| IO.ofExcept (Grammar.certifyBrace ebnf text "remainder")

  let guards ← Vive.Source.load "../../surface/tests/programs/scalars.vive"
  discard <| IO.ofExcept (Expressions.Boolean.certifyFile guards "boolean")

  -- A caller has a local body whose proof can assume a provider contract.
  let hosted ← Vive.Source.load "../../core/spec/examples/foreign-record-result.vive"
  discard <| IO.ofExcept (Specification.certify hosted "count")
  if (Specification.certify hosted "read").isOk then
    throwError "the foreign declaration 'read' has no local body to certify"

  -- The split view writes two disjoint ranges and rejoins before release.
  let split ← Vive.Source.load "../../core/examples/split-view.vive"
  discard <| IO.ofExcept (Specification.certify split "main")

-- The client calls a byte reader and a generic copier from its dependency.
open Vive.Compiler.Package in
run_cmd
  let dir := "../../core/tests/integration/packages"
  let wire ← admitSources {identity := "wire", directory := dir ++ "/wire", sources := ["lib.vive"]} [] []
  let client ← admitSources {identity := "direct", directory := dir ++ "/direct", sources := ["client.vive"]}
    [wire.product.image] []
  let sources := [wire, client]
  discard <| IO.ofExcept (Specification.certifyPackage (sources.map (·.product.image)) sources "direct_read")
