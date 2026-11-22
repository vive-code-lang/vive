-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.Syntax.Variants
import Vive.Source.Syntax

namespace Vive.Surface.Frame

structure RecordShape where
  parameters : List String
  fields : List (String × String)
  alternatives : Std.HashMap String (List (String × String)) := {}
  hostName : Option String := none
  integerAlias : Bool := false
  indexed : Option (String × String) := none
  deriving Inhabited

abbrev RecordShapes := Std.HashMap String RecordShape

private def fieldList (tokens : List String) : Option (List (String × String)) := do
  let mut shape := #[]
  for field in tokens do
    if ["read","order"].contains field then continue
    let [key,ty] := field.splitOn ":" | none
    shape := shape.push (key,ty)
  return shape.toList

partial def specializeType (bindings : List (String × String)) (ty : String) : Except String String := do
  if ty.toInt?.isSome then return ty
  if let some actual := bindings.lookup ty then return actual
  let (name,args) ← Core.typeApplication ty
  if args.isEmpty then return ty
  return name ++ "<" ++ String.intercalate "," (← args.mapM (specializeType bindings)) ++ ">"

/-- Bind a previously declared shape at its actual generic arguments.
    Aliases preserve field names and loan origins when used for projection. -/
private def RecordShape.bind (shape : RecordShape) (args : List String) :
    Except String RecordShape := do
  unless shape.parameters.length == args.length do throw "wrong number of record type arguments"
  let bindings := shape.parameters.zip args
  let fields := fun (xs : List (String × String)) => xs.mapM fun (n,ty) => do
    return (n, ← specializeType bindings ty)
  let mut alternatives := {}
  for (tag,fs) in shape.alternatives do alternatives := alternatives.insert tag (← fields fs)
  return {shape with fields := ← fields shape.fields, parameters := [], alternatives}

def RecordShapes.fixedInteger (shapes : RecordShapes) (ty : String) :=
  ty != "word" && ((Core.IntRep.ofName? ty).isSome || ty.startsWith "range<" ||
    shapes[ty]?.any (·.integerAlias))

/-- A typed index yields a copied resident. A shared reference inherits
    the indexed representation of its target. -/
def RecordShapes.indexed? (shapes : RecordShapes) (ty : String) : Option (String × String) := do
  let (carrier,args) ← (Core.typeApplication ((ty.splitOn "@").head!)).toOption
  let (carrier,args) ← match carrier,args with
    | "ref",[target] => (Core.typeApplication target).toOption
    | _,_ => some (carrier,args)
  match carrier,args with
  | "array",[elem,_] => some ("array",elem)
  | "view",[elem] | "mutview",[elem] => some ("view",elem)
  | "slice",[elem] => some ("slice",elem)
  | "buffer",[elem] => some ("buffer",elem)
  | _,_ =>
    let shape ← shapes[carrier]?
    let (kind,elem) ← shape.indexed
    return (kind,← (specializeType (shape.parameters.zip args) elem).toOption)

def RecordShapes.add (shapes : RecordShapes) (words : List String) : RecordShapes := Id.run do
  let (_,_,words) := Source.recordModifiers words
  if let ["type",lhs,"=",rhs] := words then
    let .ok (alias,params) := Core.declaredName lhs | return shapes
    let .ok (target,args) := Core.typeApplication rhs | return shapes
    if let some item := shapes.indexed? rhs then
      return shapes.insert alias {parameters := params, fields := [], indexed := some item}
    if (Core.IntRep.ofName? target).isSome || target == "range" then
      return shapes.insert alias {parameters := params, fields := [], integerAlias := true}
    let some shape := shapes[target]? | return shapes
    let .ok resolved := shape.bind args | return shapes
    return shapes.insert alias {resolved with parameters := params}
  let kind :: type :: fields := words | return shapes
  unless ["record","resource","variant","host"].contains kind do return shapes
  let .ok (name,params) := Core.typeApplication type | return shapes
  let tokens := (Source.recordMembers fields).fields
  if kind == "variant" then
    let mut cases := {}
    for row in Core.Syntax.Variants.alternatives (if tokens.head? == some "=" then tokens.drop 1 else tokens) do
      let tag :: payload := row | return shapes
      let some fs := fieldList payload | return shapes
      cases := cases.insert tag fs
    return shapes.insert name {parameters := params, fields := [], alternatives := cases}
  let some fs := fieldList tokens | return shapes
  let hostName := if kind == "host" then some name else none
  return shapes.insert name {parameters := params, fields := fs, hostName}

/-- A host projection uses the nominal declaration even through a local type alias. -/
def RecordShapes.hostName? (shapes : RecordShapes) (ty : String) : Option String :=
  shapes[ty]?.bind (·.hostName)

def RecordShapes.hostField? (shapes : RecordShapes) (ty field : String) : Option String := do
  let shape ← shapes[ty]?
  guard shape.hostName.isSome
  shape.fields.lookup field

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
