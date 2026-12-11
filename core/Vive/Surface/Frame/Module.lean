-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Entry
import Vive.Surface.Frame.Heads

namespace Vive.Surface.Frame

def readDeclaration (p : Pending) (ordinary : Bool) : Parse Pending := do
  return p.addEntries (← readEntries p.unit.file ordinary)

open scoped Pass.Recursion in
def readDeclarations (file : Option String) (ordinary : Bool) : Parse Pending := do
  let mut out : Pending := {unit := {file},ordinary}
  while (← Surface.peek).text != "<eof>" do
    out := out.addEntries (← readEntries file ordinary)
  return out

def moduleUnit (file : Option String) : Parse (String × Pending) := do
  let frame ← Surface.accept "frame"
  Surface.expect "module"
  let name ← Surface.reference
  Surface.expect ";"
  return (name.text,← readDeclarations file (!frame))

def readModule (path source : String) (file : Option String := none) : Except String (String × Pending) := do
  return (← Pass.finish (moduleUnit file) {path,tokens := ← lexFrame path source 1}).1

end Vive.Surface.Frame
