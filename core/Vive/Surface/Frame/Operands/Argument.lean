-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Surface.Frame

/-- Only the base and index/count slots of a window are local references.
    Field paths and type arguments otherwise preserve their source spelling. -/
@[specialize] def mapArgument [Monad m] (read : String → m String) (s : String) : m String := do
  if let [base,rest] := s.splitOn "[" then
    if rest.endsWith "]" then
      let indexes ← (rest.dropRight 1 |>.splitOn ",").mapM read
      return (← read base) ++ "[" ++ String.intercalate "," indexes ++ "]"
  read s

end Vive.Surface.Frame
