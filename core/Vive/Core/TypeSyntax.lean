-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.IR.Declarations
import Vive.SourceSlots

namespace Vive.Core

inductive TypeExpr where
  | array (count : Nat) (elem : TypeExpr)
  | integer (d : IntDomain)
  | app (name : String) (args : List TypeExpr)
  deriving Inhabited

namespace TypeExpr

/-- Commas separate arguments only in the current pair of angle brackets. -/
def scanArgs (args : Array String) (part : String) (depth : Nat) : List Char → Result (List String)
  | [] => do
    unless depth == 0 do throw "unterminated type argument"
    if part.trim.isEmpty then throw "expected a type argument"
    return (args.push part.trim).toList
  | c :: cs =>
    if c == ',' && depth == 0 then
      if part.trim.isEmpty then throw "expected a type argument before ','"
      else scanArgs (args.push part.trim) "" 0 cs
    else if c == '<' then scanArgs args (part.push c) (depth + 1) cs
    else if c == '>' then
      if depth == 0 then throw "unexpected '>' in type arguments"
      else scanArgs args (part.push c) (depth - 1) cs
    else scanArgs args (part.push c) depth cs

def arguments (source : String) := scanArgs #[] "" 0 source.toList

end TypeExpr

def typeApplication (source : String) : Result (String × List String) := do
  let s := source.trim
  if s.startsWith "slice." then return ("slice", [s.drop 6])
  let head := s.takeWhile (· != '<')
  let name ← SourceSlots.identifier head.trim
  if head == s then return (name, [])
  unless s.endsWith ">" do throw s!"expected '>' in type '{s}'"
  return (name, ← TypeExpr.arguments ((s.drop (head.length + 1)).dropRight 1))

def TypeExpr.parse : Nat → String → Result TypeExpr
  | 0, _ => throw "invalid type expression"
  | fuel + 1, source => do
    let (name, args) ← typeApplication source
    if name == "array" then
      let [elem,size] := args | throw "expected array<type,count>"
      if size == "prefix" then return .app "array" [← TypeExpr.parse fuel elem]
      let some n := size.toNat? | throw "array length must be a positive integer"
      if n == 0 then throw "array length must be a positive integer"
      return .array n (← TypeExpr.parse fuel elem)
    if name == "range" && !args.isEmpty then return .integer (← IntDomain.parseRange args)
    return .app name (← args.mapM (TypeExpr.parse fuel))

def TypeExpr.read (s : String) := TypeExpr.parse (s.length + 1) s

def TypeExpr.render : TypeExpr → String
  | .array n elem => s!"array<{elem.render},{n}>"
  | .integer d => d.spelling
  | .app "array" [elem] => s!"array<{elem.render},prefix>"
  | .app n [] => n
  | .app n args => n ++ "<" ++ String.intercalate "," (args.map TypeExpr.render) ++ ">"

/-- Name and canonical argument spellings of a call, including nested types. -/
def nameArg (source : String) : Result (String × List String) := do
  if Vive.Identifier.valid source (allowHyphen := true) then return (source, [])
  let .app name args ← TypeExpr.read source | throw "expected a procedure name"
  return (name, args.map TypeExpr.render)

/-- A packed layout in the byte-view constructor specifies its scalar
    encoding and order. It is resolved before nominal type arguments. -/
def TypeExpr.packed? (name : String) (args : List TypeExpr) : Option (Bool × PackedFormat) := do
  guard (name == "bytes" || name == "mutbytes")
  let [.app layout []] := args | none
  return (name == "mutbytes", ← PackedFormat.scalar? layout)

def TypeExpr.builtinAtom : String → Option Ty
  | "f32" => some (.fp .binary32) | "f64" => some (.fp .binary64)
  | "bool" => some .boolean | "str" => some (.host .text)
  | "word" => some .word | "u8" => some .octet | "owner" => some .owner | "span" => some .span
  | "bytes" => some .bytes | "mutbytes" => some .mutbytes
  | n => (IntRep.ofName? n).map fun r => .integer (.full r)

def reservedTypeName (name : String) := (TypeExpr.builtinAtom name).isSome || ["view","mutview","array","range", "destinations","destination","cell", "buffer", "slots", "compact", "ref", "slice", "mutslice"].contains name

/-- The source name, type parameters and procedure-only bounds from a header. -/
structure ProcedureName where
  name : String
  params : List String
  keyParams : List String
  orderParams : List String
  floatFamily : Bool

def ProcedureName.parameter (arg : String) : Result (String × String) := do
  let (param, bound) ← match (arg.splitOn ":").map String.trim with
    | [n] => pure (n, "")
    | [n, "key"] => pure (n, "key")
    | [n, "ord"] => pure (n, "ord")
    | [n, "float"] => pure (n, "float")
    | _ => throw s!"expected a type parameter name, 'name:key', 'name:ord', or 'name:float', got '{arg}'"
  let n ← SourceSlots.identifier param
  if reservedTypeName n then throw s!"reserved type name '{n}'"
  return (n, bound)

def declaredProc (source : String) : Result ProcedureName := do
  let (name, args) ← typeApplication source
  let binds ← args.mapM ProcedureName.parameter
  let params := binds.map Prod.fst
  unless params.Nodup do throw s!"duplicate type parameter in '{name}'"
  let floatFamily := binds.any (·.2 == "float")
  if floatFamily && params.length != 1 then throw "a float parameter must be the only type parameter"
  return ⟨name, params, (binds.filter (·.2 == "key")).map Prod.fst,
    (binds.filter (·.2 == "ord")).map Prod.fst, floatFamily⟩

def declaredName (source : String) : Result (String × List String) := do
  let d ← declaredProc source
  unless d.keyParams.isEmpty && d.orderParams.isEmpty && !d.floatFamily do
    throw "type constraints belong in procedure declarations"
  return (d.name, d.params)

end Vive.Core
