-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.CoreSyntax.Ebnf.Reference

open ViveProofs

run_cmd
  let markdown ← IO.FS.readFile "../../core/spec/SPEC.md"
  let reference ← IO.ofExcept (CoreSyntax.Ebnf.link markdown)
  let text ← IO.FS.readFile "../../core/examples/split-view.vive"
  let lines := (text.splitOn "\n").map Vive.Source.tokens
  let some words := lines.find? (·.head? == some "views") | throwError "missing split-view instruction"
  let some _ := Grammar.search reference.rules CoreSyntax.Ebnf.vocabulary (.ref "instruction") words
    | throwError "split-view instruction does not derive from the Core EBNF"
  let path := "../../core/spec/examples/projected-owned-value.vive"
  let packed := ((← IO.FS.readFile path).splitOn "\n").map Vive.Source.tokens
  let some (_ :: slots) := packed.find? (·.head? == some "locals") | throwError "missing projection locals"
  for word in slots do
    discard <| IO.ofExcept (reference.readSlot {} [] path word)
  IO.println s!"Checked split-view syntax and {slots.length} typed slots using {reference.rules.length} Core EBNF productions."
