-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.TypeSyntax
import Vive.Source.Delimited
import Vive.Source.TypeGroups

/-! A place annotation pairs a type application with an optional loan origin.
    Specialization changes the type, forwarding changes the origin. -/
namespace Vive.Surface.Frame

def unanchored (ty : String) := Text.before ty '@'

/-- A method or interface name may be qualified by a package alias. Only
    the type arguments follow Core's nominal application grammar. -/
def qualifiedApplication (target : String) : Except String (String × List String) := do
  let name := Text.before target '<'
  if name == target then return (name, [])
  return (name, ← Core.TypeExpr.applicationArgs target.trimRight name)

/-- The last dot before the type arguments separates a member from its
    qualifier. Keep any package name and type arguments intact. -/
@[inline] def qualifiedMember? (target : String) : Option (String × String × String) := do
  guard (target.contains '.')
  let stem : Substring := ⟨target,0,⟨Text.scan target (· != '<')⟩⟩
  let member := stem.takeRightWhile (· != '.')
  guard (member.startPos != 0 && !member.isEmpty)
  return (target.extract 0 ⟨member.startPos.byteIdx-1⟩,member.toString,target.extract stem.stopPos target.endPos)

partial def specializeType (bindings : List (String × String)) (ty : String) : Except String String := do
  if (Core.decimalInt? ty).isSome then return ty
  if let some actual := bindings.lookup ty then return actual
  let (name,args) ← Core.typeApplication ty
  if args.isEmpty then return ty
  return name ++ "<" ++ String.intercalate "," (← args.mapM (specializeType bindings)) ++ ">"

def specializeAnnotation (bindings : List (String × String)) (ty : String) : Except String String := do
  let value := unanchored ty
  let actual ← specializeType bindings value
  return if value == ty then actual else actual ++ ty.drop value.length

/-- Rename sources without changing alternatives or simultaneous loans. -/
def mapAnchors (spelling : String) (root : String → String) : String :=
  match Text.splitField? spelling '@' with
  | some (head,some roots) =>
    let groups := (Source.splitFields roots '&').map fun group =>
      "|".intercalate ((Source.splitFields group '|').map root)
    head ++ "@" ++ "&".intercalate groups
  | _ => spelling

/-- A forwarded place can be a field of the borrowing root. -/
def reanchor (spelling : String) (actual : String → String) : String :=
  mapAnchors spelling fun n => (actual n).takeWhile (· != '.')

def typeArityError (name : String) (params : List String) (count : Nat) :=
  let decl := (Core.Ty.named name (params.map Core.Ty.var)).spelling
  let noun := if params.length == 1 then "argument" else "arguments"
  s!"'{decl}' expects {params.length} type {noun}, found {count}"

/-- Bind the complete argument list in declaration order. -/
def bindTypeArguments (name : String) (params args : List String) : Except String (List (String × String)) := do
  unless args.length == params.length do throw (typeArityError name params args.length)
  return params.zip args

/-- Read the selected type arguments, excluding array lengths and packed formats. -/
def typeRoots (types : List String) : List String :=
  types.flatMap fun t => names t.length (unanchored t)
where
  names : Nat → String → List String
    | 0, _ => []
    | fuel+1, t => Id.run do
      if t.front == '&' then return names fuel (t.drop 1)
      if t.back == ']' then
        let item := (t.toSubstring.dropRightWhile (· != '[')).dropRight 1
        return names fuel item.toString
      let head := Text.before t '<'
      if head == t then return [head.trim]
      let args := (Core.TypeExpr.applicationArgs t head).toOption.getD []
      let name := head.trim
      if let [layout] := args then
        if name == "ref" then return names fuel layout
        if (Core.TypeExpr.packed? name [.app layout []]).isSome then return []
      let kind := Source.memberName name
      if kind == "array" then
        if let [item,_] := args then return names fuel item
      if kind == "range" then return []
      return name :: args.flatMap (names fuel)

end Vive.Surface.Frame
