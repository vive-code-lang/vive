-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.CoreSyntax.Ebnf.Reader
import ViveProofs.CoreSyntax.Ebnf.Storage
import ViveProofs.CoreSyntax.Ebnf.Instructions

/-! A successful link supplies the maintained productions together
    with the hypotheses of the parser correspondence theorems. -/
namespace ViveProofs.CoreSyntax.Ebnf

structure Reference (markdown : String) where
  rules : Grammar.Rules
  document : Document markdown rules
  views : Views rules
  edges : Edges rules
  storage : Storage rules
  forms : Grammar.Supplies rules instructions

def link (markdown : String) : Except String (Reference markdown) := do
  match result : read markdown with
  | .error e => throw e
  | .ok rules =>
    if v : Views rules then
      if e : Edges rules then
        if s : Storage rules then
          let forms ← Grammar.supply rules instructions
          return ⟨rules,read_iff.mp result,v,e,s,forms.down⟩
        else throw "unrecognized Core foreign mode or table width"
      else throw "unrecognized Core continuation syntax"
    else throw "unrecognized Core view program or access mode"

end ViveProofs.CoreSyntax.Ebnf
