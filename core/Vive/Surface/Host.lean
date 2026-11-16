-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Provider.Model
import Vive.Surface.Types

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

def storage : Ty → Option String
  | .host n => some n
  | .hostSlice (.host n) => some ("slice." ++ n)
  | .hostSlice .text => some "slice.str"
  | .text => some "str"
  | .rawWord => some "word"
  | .named "Bool" => some "bool"
  | _ => none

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

inductive Step where
  | field (site : Site) (record member : String) (ty : Ty)
  | index (site : Site) (position : Expr) (ty : Ty)
  | length (site : Site)
  deriving Inhabited, Repr

structure Path where
  root : Token
  rootType : Ty
  steps : Array Step
  type : Ty
  deriving Inhabited, Repr

def resolve (env : Schemas) (locals : String → Option Ty) (expr : Expr) : Except String (Option Path) := do
  let rec walk : Expr → Except String (Option Path)
    | .name t => do
      let some ty := locals t.text | return none
      match ty with
      | .host _ | .hostSlice _ => return some ⟨t,ty,#[],ty⟩
      | _ => return none
    | .field base name => do
      let some p ← walk base | return none
      match p.type with
      | .hostSlice _ =>
        unless name.text == "len" do throw "host slice only exposes len"
        return some {p with type := .rawWord, steps := p.steps.push (.length name.toSite)}
      | .host record =>
        let some fields := env[record]? | throw s!"missing checked host schema for {record}"
        let some (_,ty) := fields.find? (fun f => f.1 == name.text) | throw s!"unknown host field {record}.{name.text}"
        return some {p with type := ty, steps := p.steps.push (.field name.toSite record name.text ty)}
      | _ => throw "host path intermediates require a checked host record"
    | .index base site i => do
      let some p ← walk base | return none
      let .hostSlice elem := p.type | throw "host indexing requires a checked slice"
      return some {p with type := elem, steps := p.steps.push (.index site i elem)}
    | _ => return none
  walk expr

end Vive.Surface.Host
