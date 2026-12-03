-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.C.Objects.Machine.State

namespace Vive.C.Objects.Machine
abbrev References := List (String × String)

def referenceType (text : String) : Option (String × String) := do
  let [.name "typedef",.name "const",.name elem,.symbol "*",.name id,.symbol ";"] ← Scalar.Lexer.tokenize text | none
  guard (Scalar.Lexer.identifier id)
  return (id,elem)

def references (decls : List String) := (decls.flatMap (·.splitOn "\n")).filterMap referenceType

end Vive.C.Objects.Machine
