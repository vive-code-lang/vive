-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.Syntax.Variants
import Vive.Source.Syntax

namespace Vive.Surface.Frame

structure RecordShape where
  parameters : List String
  fields : List (String × String)
  alternatives : Std.HashMap String (List (String × String)) := {}
  deriving Inhabited

abbrev RecordShapes := Std.HashMap String RecordShape

private def fieldList (tokens : List String) : Option (List (String × String)) := do
  let mut shape := #[]
  for field in tokens do
    if ["read","order"].contains field then continue
    let [key,ty] := field.splitOn ":" | none
    shape := shape.push (key,ty)
  return shape.toList

def RecordShapes.add (shapes : RecordShapes) (words : List String) : RecordShapes := Id.run do
  let words := if ["sealed","private"].contains (words.headD "") then words.drop 1 else words
  let kind :: type :: fields := words | return shapes
  unless ["record","resource","variant"].contains kind do return shapes
  let .ok (name,params) := Core.typeApplication type | return shapes
  let tokens := (Source.recordMembers fields).fields
  if kind == "variant" then
    let mut cases := {}
    for row in Core.Syntax.Variants.alternatives (if tokens.head? == some "=" then tokens.drop 1 else tokens) do
      let tag :: payload := row | return shapes
      let some fs := fieldList payload | return shapes
      cases := cases.insert tag fs
    return shapes.insert name ⟨params,[],cases⟩
  let some shape := fieldList tokens | return shapes
  return shapes.insert name ⟨params,shape,{}⟩

partial def specializeType (bindings : List (String × String)) (ty : String) : Except String String := do
  if let some actual := bindings.lookup ty then return actual
  let (name,args) ← Core.typeApplication ty
  if args.isEmpty then return ty
  return name ++ "<" ++ String.intercalate "," (← args.mapM (specializeType bindings)) ++ ">"

def RecordShapes.fields (shapes : RecordShapes) (ty : String) (tag : Option String := none) : Except String (List (String × String)) := do
  let (name,args) ← Core.typeApplication ((ty.splitOn "@").head!)
  let some shape := shapes[name]? | throw s!"unknown record '{name}'"
  unless shape.parameters.length == args.length do throw s!"wrong number of type arguments for '{name}'"
  let bindings := shape.parameters.zip args
  let fields ← match tag with
    | some n => shape.alternatives[n]?.elim (throw s!"unknown {name} alternative '{n}'") pure
    | none => pure shape.fields
  fields.mapM fun (field,t) => do return (field,← specializeType bindings t)

end Vive.Surface.Frame
