-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Lean
import ViveProofs.Grammar.Search
import ViveProofs.Grammar.Read
import ViveProofs.Parser

/-! Check logical call specialization and arithmetic range bounds in
    both the production reader and the maintained EBNF. -/

open ViveProofs

run_cmd
  let text ← IO.FS.readFile "../../surface/spec/grammar.ebnf"
  let grammar ← IO.ofExcept (Grammar.read text)
  for expr in ["first<word,word>(x,y)", "x in y +% 1 .. z"] do
    let tokens ← IO.ofExcept (Vive.Surface.lexMixed "expression" expr 1)
    let cursor : Vive.Surface.Cursor := {path := "expression",tokens,logicalFrame := true}
    let (_,stop) ← IO.ofExcept (Vive.Surface.Pass.finish (Vive.Surface.expression 1) cursor)
    unless stop.pos + 1 == tokens.size do throwError "incomplete logical read of {expr}"
    let found := Grammar.search grammar Grammar.Lexical.vocabulary (.ref "logical-value") tokens.toList.dropLast
    unless found.isSome do throwError "missing logical-value derivation for {expr}"
