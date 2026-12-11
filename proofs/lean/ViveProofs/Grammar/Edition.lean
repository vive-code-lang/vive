-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import ViveProofs.Grammar.Keywords
import ViveProofs.Grammar.Read

/-! Read the published EBNF and check its reserved words against the lexer. -/
namespace ViveProofs.Grammar

structure Edition (ebnf : String) where
  rules : Rules
  grammar : read ebnf = .ok rules
  keywords : DeclaredKeywords rules

def readEdition (ebnf : String) : Except String (Edition ebnf) := do
  match h : read ebnf with
  | .error reason => throw reason
  | .ok g =>
    if declared : DeclaredKeywords g then return ⟨g, h, declared⟩
    throw "the EBNF 'reserved-word' production differs from the Surface lexical rules"

end ViveProofs.Grammar
