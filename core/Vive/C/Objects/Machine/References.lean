-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer

namespace Vive.C.Objects.Machine
abbrev References := List (String × String)

def referenceType (text : String) : Option (String × String) := do
  let [.name "typedef",.name "const",.name elem,.symbol "*",.name id,.symbol ";"] ← Scalar.Lexer.tokenize text | none
  guard (Scalar.Lexer.identifier id)
  return (id,elem)

def referencesIn (lines : List String) : References := lines.filterMap referenceType

def references (decls : List String) := decls.flatMap fun text => referencesIn (text.splitOn "\n")

end Vive.C.Objects.Machine
