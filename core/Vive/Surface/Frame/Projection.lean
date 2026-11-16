-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Source.Syntax

namespace Vive.Surface.Frame

structure RecordShape where
  parameters : List String
  fields : List (String × String)
  deriving Inhabited

abbrev RecordShapes := Std.HashMap String RecordShape

def RecordShapes.add (shapes : RecordShapes) (words : List String) : RecordShapes := Id.run do
  let words := if words.head? == some "private" then words.drop 1 else words
  let kind :: type :: fields := words | return shapes
  unless kind == "record" || kind == "resource" do return shapes
  let .ok (name,params) := Core.typeApplication type | return shapes
  let mut shape := #[]
  for field in (Source.recordMembers fields).fields do
    if ["read","order"].contains field then continue
    let [key,ty] := field.splitOn ":" | return shapes
    shape := shape.push (key,ty)
  return shapes.insert name ⟨params,shape.toList⟩

partial def specializeType (bindings : List (String × String)) (ty : String) : Except String String := do
  if let some actual := bindings.lookup ty then return actual
  let (name,args) ← Core.typeApplication ty
  if args.isEmpty then return ty
  return name ++ "<" ++ String.intercalate "," (← args.mapM (specializeType bindings)) ++ ">"

def RecordShapes.fields (shapes : RecordShapes) (ty : String) : Except String (List (String × String)) := do
  let (name,args) ← Core.typeApplication ((ty.splitOn "@").head!)
  let some shape := shapes[name]? | throw s!"unknown record '{name}'"
  unless shape.parameters.length == args.length do throw s!"wrong number of type arguments for '{name}'"
  let bindings := shape.parameters.zip args
  shape.fields.mapM fun (field,t) => do return (field,← specializeType bindings t)

end Vive.Surface.Frame
