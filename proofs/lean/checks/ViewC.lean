-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Renderer.Views
import ViveProofs.Supplied

open ViveProofs.Renderer.Views Vive.Compiler.Rendered Vive.Core

private def request (value : Bool) : Request :=
  {symbol := "vive_bytes", options := {valueRoots := if value then ["vive_bytes"] else []}}

run_cmd
  -- A four-range cached preflight, two of them read-only.
  let program ← Vive.Compiler.load "../../core/bench/utf8-mutate/replace.vive"
  discard <| IO.ofExcept (certify (request false) program "replace_history")

  -- The output lanes use both the pointer and struct return forms.
  let dir := "../../surface/tests/libraries/"
  let client ← ViveProofs.Supplied.Snapshot.load (dir ++ "scoped-byte-traversal/source.vive") (dir ++ "mutable-bytes/provider.vive")
  let source ← IO.ofExcept client.compile
  discard <| IO.ofExcept (certify (request true) source.program "run")
  let e ← IO.ofExcept (certify (request false) source.program "run")

  -- A valid-looking check names the first pointer twice, leaving a
  -- potential alias between the second result and the input bytes.
  let test := "vv_byte_ranges_overlap(p0, n0, result1, sizeof *result1)"
  let alias := test.replace "result1" "result0"
  let product := { e.product with unit := { e.product.unit with definitions := [e.header.text.replace test alias] } }
  if (Native.ViewC.inspect e.original "vive_bytes" false product).isOk then throwError "accepted missing alias check"
