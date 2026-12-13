-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Surface.Frame

@[inline] def windowParts? (word : String) : Option (String × List String) := do
  guard (word.back == ']')
  let [base,rest] := word.splitOn "[" | none
  return (base,(rest.dropRight 1).splitOn ",")

/-- Only the base and index/count slots of a window are local references.
    Field paths and type arguments otherwise preserve their source spelling. -/
@[specialize] def mapArgument [Monad m] (read : String → m String) (s : String) : m String := do
  let some (base,coords) := windowParts? s | read s
  let indexes ← coords.mapM read
  return (← read base) ++ "[" ++ String.intercalate "," indexes ++ "]"

end Vive.Surface.Frame
