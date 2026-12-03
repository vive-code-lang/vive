-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.CoreSyntax.Ebnf.Reference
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
  let fieldPath := "../../core/spec/examples/named-byte-fields.vive"
  let some first := (← IO.FS.lines fieldPath)[0]? | throwError "missing bytefields declaration"
  let layout ← IO.ofExcept (reference.readByteFields first)
  let schema := "../../core/spec/examples/structural-frame.vive"
  let frames ← IO.ofExcept (reference.readFrames (← IO.FS.readFile schema) (some schema))
  IO.println s!"Checked named frame declarations ({frames.val.length}), {layout.val.fields.length} byte fields, split-view syntax and {slots.length} typed slots using {reference.rules.length} Core EBNF productions."
