-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Grammar.Read
import ViveProofs.Parser.Logical.Certificate

/-! Replay the source, AST and EBNF certificates on logical expressions.
    The two uses of a double angle distinguish a type close from a shift. -/
open ViveProofs

run_cmd
  let text ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let grammar ← IO.ofExcept (Grammar.read text)
  let schema ← IO.ofExcept (Parser.Logical.schema grammar)
  for expr in ["first<word,word>(x,y)", "x in y +% 1 .. z", "first<word,ref<word>>(x,y)", "x < y >> (z)"] do
    discard <| IO.ofExcept (Parser.Logical.certify schema.down "expression" expr)
