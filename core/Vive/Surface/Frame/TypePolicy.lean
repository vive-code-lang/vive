-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.TypeNames

/-! Parse the type and arithmetic policy in a file-local defaults row.
    The lexical family pass and the header and body readers share this parser. -/
namespace Vive.Surface.Frame.Logical

def typeWord (stop : List String) : Parse String :=
  TypeNames.expandNotation <$> parseWord stop

def policySuffix : Parse Source.ArithmeticMode := do
  let token ← Surface.take
  let ambient ← Surface.accept "ambient"
  let some mode := Source.ArithmeticMode.read? token.text ambient
    | Surface.syntaxError token "expected checked or wrapping after the default type"
  Surface.expect "<eof>"
  return mode

def typePolicy : Parse (String × Source.ArithmeticMode) := do
  Surface.expect "defaults"
  let ty ← typeWord ["checked", "wrapping"]
  return (ty, ← policySuffix)

def readTypePolicy (path : String) (line : Nat) (text : String) : Except String (String × Source.ArithmeticMode) := do
  return (← Pass.finish typePolicy {path,tokens := ← lexFrame path text line}).1

end Vive.Surface.Frame.Logical
