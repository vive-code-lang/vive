-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Std.Data.HashMap.Basic
import Vive.Core.Result

namespace Vive.Compiler.Package
open Core

/-- Keep the first declaration for each name. Repeated dependency
    paths must supply the same projected value for that name. -/
def unionBy [BEq β] (items : List α) (name : α → String) (value : α → β) : Result (List α) := do
  let mut seen : Std.HashMap String α := {}
  let mut out := #[]
  for item in items do
    let n := name item
    if let some prev := seen[n]? then
      unless value prev == value item do throw s!"conflicting package declaration '{n}'"
    else
      seen := seen.insert n item
      out := out.push item
  return out.toList

end Vive.Compiler.Package
