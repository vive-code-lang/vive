-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
namespace Vive.Source

/-- Each unannotated name can use the next written type on its row.
    The reader decides how to apply that type and what to do at the end. -/
@[specialize] def groupTypes (spelling : α → String) (applyType : α → String → String)
    (row : List α) (last : String) : List String :=
  (row.foldr (fun field (suffix,rest) =>
    let word := spelling field
    let next := if word.contains ':' then word.dropWhile (· != ':') else suffix
    (next,applyType field suffix :: rest)) (last,[])).2

/-- Initializers such as `p:bytes=symbol` apply only to their own slot. -/
def sharedTypes (row : List String) : List String :=
  if row.all (·.contains ':') then row else
  groupTypes (·.takeWhile (· != '=')) (fun word suffix =>
    if word.contains ':' then word else word ++ suffix) row ""

end Vive.Source
