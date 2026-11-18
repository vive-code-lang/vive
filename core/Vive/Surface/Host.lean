-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Model
import Vive.Surface.Types
import Vive.Surface.Host.Path

namespace Vive.Surface.Host

abbrev Schemas := Std.HashMap String (Array (String × Ty))

def sourceType : Core.Ty → Except String Ty
  | .word => pure .rawWord
  | .boolean => pure (.named "Bool")
  | .host (.record n) => pure (.host n)
  | .host .text => pure .text
  | .host (.slice .text) => pure (.hostSlice .text)
  | .host (.slice (.record n)) => pure (.hostSlice (.host n))
  | t => throw s!"unsupported Core host field '{t.spelling}'"

/-- Visit requested public schemas and their reachable record fields once, including cycles. -/
def schemas (catalog : Provider.Catalog) (roots : Array String) : Except String Schemas := do
  let mut result : Schemas := {}
  let mut pending := roots.toList
  while !pending.isEmpty do
    let root := pending.head!
    pending := pending.tail
    if result.contains root then continue
    let n ← match catalog.nominals[root]?, catalog.nominalErrors[root]? with
      | some decl,_ => pure decl
      | _,some why => throw s!"{root}: {why}"
      | _,_ => throw s!"missing checked public host schema: {root}"
    unless n.hostView do throw s!"{root}: requires the exact checked hostView marker"
    unless n.constructible && !n.resource && !n.hostOwned && n.params.isEmpty &&
        n.anchor.isNone && n.anchorView?.isNone && n.anchorField?.isNone &&
        n.pairedRoots?.isNone && n.pairedFields?.isNone && n.alternatives.isEmpty do
      throw s!"{root}: requires a complete available public host schema"
    let mut fields := #[]
    for f in n.fields do
      let ty ← sourceType f.ty
      match ty with
      | .host child | .hostSlice (.host child) => pending := child :: pending
      | _ => pure ()
      fields := fields.push (f.name,ty)
    result := result.insert root fields
  return result

def resolve (env : Schemas) (locals : String → Option Ty) (expr : Expr) : Except String (Option Path) :=
  resolveWith lookupField locals expr
where
  lookupField record member := do
    let some fields := env[record]? | throw s!"missing checked host schema for {record}"
    let some (_,ty) := fields.find? (fun f => f.1 == member) | throw s!"unknown host field {record}.{member}"
    return ty

end Vive.Surface.Host
