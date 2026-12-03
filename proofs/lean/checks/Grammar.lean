-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Grammar.Read
import ViveProofs.Grammar.Modules
import ViveProofs.Parser.Logical.Certificate
import ViveProofs.Parser.Layout.Emission.Update

/-! Replay the source, AST and EBNF certificates on logical expressions.
    The two uses of a double angle distinguish a type close from a shift. -/
open ViveProofs

run_cmd
  let text ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let grammar ← IO.ofExcept (Grammar.read text)
  let schema ← IO.ofExcept (Parser.Logical.schema grammar)
  for expr in ["first<word,word>(x,y)", "x in y +% 1 .. z", "first<word,ref<word>>(x,y)", "x < y >> (z)"] do
    discard <| IO.ofExcept (Parser.Logical.certify schema.down "expression" expr)

  unless decide (Parser.Layout.Emission.Update.Declared grammar) do
    throwError "the logical update shape and numeric operator table must match the parser"
  let alias := "fn probe x:word -> out:word
  let total:word
  total = x
  static for n in [al]
    tot{n} +%= 1
  out = total"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "alias" alias .logical)
  for invalid in ["out === 1","p.stamp += 1","xs[i] += 1"] do
    if (Grammar.recognize grammar "logical-line" "update" invalid .logical).isOk then
      throwError "recognized an unsupported compound assignment '{invalid}'"

  let continued := "fn probe() -> out:word
  static for (x, y) in [(2,3),
                        (5,7)]
    out = x + y"
  discard <| IO.ofExcept (Grammar.recognize grammar "logical-program" "continued" continued .logical)

  let terms ← IO.ofExcept (Grammar.read "program = term | \"pair\", term, term; term = \">\" | IDENT, [ \"<\", term, \">\" ];")
  discard <| IO.ofExcept (Grammar.recognize terms "program" "nested" "A<B<C>>" .mixed)
  if (Grammar.recognize terms "program" "operators" "pair >>" .mixed).isOk then
    throwError "split a shift into two standalone operators"
