-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure

namespace Vive.Surface

abbrev GeneratedHelpers := Std.HashMap (String × String) Source.Declaration

def GeneratedHelpers.add (scope : String) (state : GeneratedHelpers × Array Source.Declaration)
    (d : Source.Declaration) : GeneratedHelpers × Array Source.Declaration := Id.run do
  let (seen,result) := state
  let name? := match d.procedure with
    | some proc => some proc.name
    | none => match d.header.words with
      | ["private","ambient","fn",name,"=",_] => some name
      | _ => none
  if let some name := name? then
    let key := (scope,name)
    if let some first := seen[key]? then
      if first.headerWords == d.headerWords && first.body.map (·.words) == d.body.map (·.words) then
        return state
    else return (seen.insert key d,result.push d)
  return (seen,result.push d)

/-- Callers projecting the same formals share a frame in their physical
    module. Preserve the first site's location. A different declaration
    with the same name remains visible to ordinary duplicate checking. -/
def GeneratedHelpers.collect (known : GeneratedHelpers) (decls : Array Source.Declaration)
    (scope := "") (start := 1) : GeneratedHelpers × Array Source.Declaration := Id.run do
  if decls.size ≤ start then return (known,decls)
  return decls.foldl (GeneratedHelpers.add scope) (known,decls.extract 0 start) (start := start)

end Vive.Surface
