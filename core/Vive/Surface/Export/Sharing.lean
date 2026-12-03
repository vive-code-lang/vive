-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Syntax

namespace Vive.Surface

abbrev GeneratedHelpers := Std.HashMap (String × String) Source.Declaration

/-- Callers projecting the same formals share a frame in their physical
    module. Preserve the first site's location. A different declaration
    with the same name remains visible to ordinary duplicate checking. -/
def GeneratedHelpers.collect (known : GeneratedHelpers) (decls : Array Source.Declaration)
    (scope := "") (start := 1) : GeneratedHelpers × Array Source.Declaration := Id.run do
  if decls.size ≤ start then return (known,decls)
  let mut result := decls.extract 0 start
  let mut seen := known
  for d in decls[start:] do
    if let some proc := d.procedure then
      let key := (scope,proc.name)
      if let some first := seen[key]? then
        if first.header.words == d.header.words && first.body.map (·.words) == d.body.map (·.words) then
          continue
      else seen := seen.insert key d
    result := result.push d
  return (seen,result)

end Vive.Surface
