-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Heads
import Vive.Surface.Syntax.Declarations
import Vive.Surface.Frame.Pending
import Vive.Source.RecordSyntax

/-! A public, unmarked product of primitive integers or Booleans has
    a value spelling and an ordinary place header with the same fields. -/
namespace Vive.Surface.Frame
open Std (HashSet)

/-- Adjacent names share one located type. A leading `read` or
    `order` marks the group only when another name follows. -/
def primitiveProduct (known : Thunk (HashSet String)) (fields : Array (Token × TypeRef)) : Bool := Id.run do
  let mut group : Option Token := none
  let mut marked := false
  for (n,ref) in fields do
    let .named t := ref | return false
    if group.any (fun first => first.line == t.line && first.column == t.column && first.text == t.text) then
      if marked then return false
    else
      unless Core.reservedTypeName t.text && sharedField t.text && !known.get.contains t.text do return false
      group := some t
      marked := Source.RecordMembers.isMarker n.text
  return true

def declaredTypes (m : ParsedModule) : Thunk (HashSet String) :=
  Thunk.mk fun _ => m.declarations.foldl (fun s d =>
    if d.value matches .domain .. | .sum .. | .record .. | .resource .. then s.insert d.name.text else s) {}

def primitiveFields? (known : Thunk (HashSet String)) (d : Decl) : Option (Array (Token × TypeRef)) := do
  let .record fields := d.value | none
  guard (d.isPublic && !Core.reservedTypeName d.name.text && primitiveProduct known fields)
  return fields

def hasPublicProduct (m : ParsedModule) : Bool :=
  let known := declaredTypes m
  m.declarations.any fun d => (primitiveFields? known d).isSome

def primitiveRecords (file : Option String) (m : ParsedModule) : Array Source.Declaration :=
  let known := declaredTypes m
  m.declarations.filterMap fun d => do
    let fields ← primitiveFields? known d
    let rows := fields.toList.map (fun (n,ty) => n.text ++ ":" ++ ty.spelling)
    let words := "record" :: d.name.text :: rows
    return {header := ⟨d.name.line,words,file,d.name.column⟩}

def visibleProducts (p : Pending) (m : ParsedModule) : Pending :=
  let types := primitiveRecords p.unit.file m
  {p with unit := {p.unit with declarations := p.unit.declarations ++ types}}

/-- A pure value implementation has no pending place bodies. Its
    public products can still supply nominal declarations in a package. -/
def productFrame? (path : String) (m : ParsedModule) : Option Pending :=
  let types := primitiveRecords (some path) m
  if types.isEmpty then none else some {unit := {file := some path,declarations := types},ordinary := true}

end Vive.Surface.Frame
