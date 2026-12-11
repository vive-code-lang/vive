-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Model
import Vive.Surface.Host.Path

namespace Vive.Surface.Host

def sourceType : Core.Ty → Except String Ty
  | .word => pure .rawWord
  | .boolean => pure (.named "Bool")
  | .host (.record n) => pure (.host n)
  | .host .text => pure .text
  | .host (.slice .text) => pure (.hostSlice .text)
  | .host (.slice (.record n)) => pure (.hostSlice (.host n))
  | t => throw s!"unsupported Core host field '{t.spelling}'"

/-- Add one public root and its reachable records. Sharing the result across roots
    visits each record once and keeps errors with the original request. -/
def collect (catalog : Provider.Catalog) (known : Schemas) (name : String) : Except String Schemas := do
  let mut result := known
  let mut pending := [name]
  while !pending.isEmpty do
    let root := pending.head!
    pending := pending.tail
    if result.contains root then continue
    let some decl := catalog.nominals[root]? | throw s!"missing checked public host schema: {root}"
    let n ← decl.read root
    unless n.hostView do throw s!"{root}: requires the exact checked hostView marker"
    unless n.constructible && !n.resource && !n.hostOwned && n.params.isEmpty &&
        n.anchor.isNone && n.anchorView?.isNone && n.anchorField?.isNone &&
        n.pairedRoots?.isNone && n.pairedFields?.isNone && n.alternatives.isEmpty do
      throw s!"{root}: requires a complete available public host schema"
    let mut fields := #[]
    for f in n.fields do
      let ty ← (sourceType f.ty).mapError fun why => s!"{root}.{f.name}: {why}"
      match ty with
      | .host child | .hostSlice (.host child) => pending := child :: pending
      | _ => pure ()
      fields := fields.push (f.name,ty)
    result := result.insert root fields
  return result

def schemas (catalog : Provider.Catalog) (roots : Array String) : Except String Schemas :=
  roots.foldlM (collect catalog) {}

end Vive.Surface.Host
