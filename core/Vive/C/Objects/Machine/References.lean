-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Scalar.Lexer
import Vive.Source.Delimited

namespace Vive.C.Objects.Machine
abbrev References := List (String × String)

def referenceType (text : String) : Option (String × String) := do
  let first := text.toSubstring.dropWhile Scalar.Lexer.spaces
  guard (first.dropPrefix? "typedef".toSubstring).isSome
  let [.name "typedef",.name "const",.name elem,.symbol "*",.name id,.symbol ";"] ← Scalar.Lexer.tokenize text | none
  guard (Scalar.Lexer.identifier id)
  return (id,elem)

def referencesIn (lines : List String) : References := lines.filterMap referenceType

def references (decls : List String) := decls.flatMap fun text => referencesIn (Source.splitFields text '\n')

end Vive.C.Objects.Machine
