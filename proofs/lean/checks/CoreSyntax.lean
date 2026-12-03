-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.CoreSyntax.Ebnf.Original.Snapshot
import ViveProofs.CoreSyntax.File.Source

open ViveProofs

private def bodyWords (path : String) : IO (List (List String)) := do
  let m ← IO.ofExcept (CoreSyntax.File.certify (← IO.FS.readFile path) (some path))
  return m.val.declarations.toList.flatMap (fun d => d.body.toList.map (·.words))

run_cmd
  let markdown ← IO.FS.readFile "../../core/spec/SPEC.md"
  let reference ← IO.ofExcept (CoreSyntax.Ebnf.link markdown)
  let lines ← bodyWords "../../core/examples/split-view.vive"
  let some words := lines.find? (·.head? == some "views") | throwError "missing split-view instruction"
  let some _ := Grammar.search reference.rules CoreSyntax.Ebnf.vocabulary (.ref "instruction") words
    | throwError "split-view instruction does not derive from the Core EBNF"
  let path := "../../core/spec/examples/projected-owned-value.vive"
  let packed ← bodyWords path
  let some (_ :: slots) := packed.find? (·.head? == some "locals") | throwError "missing projection locals"
  for word in slots do
    discard <| IO.ofExcept (reference.readSlot {} [] path word)
  let point := "../../core/spec/examples/host.vive"
  let nominal ← IO.ofExcept (reference.readOriginal (← IO.FS.readFile point))
  let fieldPath := "../../core/spec/examples/named-byte-fields.vive"
  let some first := (← IO.FS.lines fieldPath)[0]? | throwError "missing bytefields declaration"
  let layout ← IO.ofExcept (reference.readByteFields first)
  let schema := "../../core/spec/examples/structural-frame.vive"
  let frames ← IO.ofExcept (reference.readFrames (← IO.FS.readFile schema) (some schema))
  let imported ← Vive.Source.load "../../core/tests/integration/place_values/policy.vive"
  discard <| IO.ofExcept (reference.readSnapshot imported)
  let pair := "../../core/bench/slice-chunks/mutable/pair-binding.vive"
  let text ← IO.FS.readFile pair
  discard <| IO.ofExcept (reference.readOriginal text)
  let m ← IO.ofExcept (CoreSyntax.File.certify text (some pair))
  let heads := m.val.declarations
  let some method := heads.find? (CoreSyntax.Ebnf.methodStart ·.header.words) | throwError "missing method"
  let some binding := heads.find? (·.header.words.head? == some "bind") | throwError "missing binding"
  discard <| IO.ofExcept (reference.readMethod method)
  discard <| IO.ofExcept (reference.readBinding {} pair (Vive.Frontend.locatedLine pair binding.header))
  IO.println s!"Checked nominal headers ({nominal.val.records.length}), method and binding syntax, named frame declarations ({frames.val.length}), {layout.val.fields.length} byte fields, split-view syntax and {slots.length} typed slots using {reference.rules.length} Core EBNF productions."
