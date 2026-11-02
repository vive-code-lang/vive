import Vive.Core.IR.Declarations
import Vive.SourceSlots

namespace Vive.Core

structure Alias where
  name : String
  params : List String
  rhs : String
  location : String
  deriving Repr, Inhabited

private inductive TypeExpr where
  | app (name : String) (args : List TypeExpr)
  deriving Inhabited

/-- Commas separate arguments only in the current pair of angle brackets. -/
private def arguments (source : String) : Result (List String) := do
  let mut args := #[]
  let mut part := ""
  let mut depth := 0
  for c in source.toList do
    if c == ',' && depth == 0 then
      if part.trim.isEmpty then throw "expected a type argument before ','"
      args := args.push part.trim
      part := ""
    else
      if c == '<' then depth := depth + 1
      if c == '>' then
        if depth == 0 then throw "unexpected '>' in type arguments"
        depth := depth - 1
      part := part.push c
  unless depth == 0 do throw "unterminated type argument"
  if part.trim.isEmpty then throw "expected a type argument"
  return (args.push part.trim).toList

private def application (source : String) : Result (String × List String) := do
  let s := source.trim
  if s.startsWith "slice." then return ("slice", [s.drop 6])
  let head := s.takeWhile (· != '<')
  let name ← SourceSlots.identifier head.trim
  if head == s then return (name, [])
  unless s.endsWith ">" do throw s!"expected '>' in type '{s}'"
  return (name, ← arguments ((s.drop (head.length + 1)).dropRight 1))

private def parseExpr : Nat → String → Result TypeExpr
  | 0, _ => throw "invalid type expression"
  | fuel + 1, source => do
    let (name, args) ← application source
    return .app name (← args.mapM (parseExpr fuel))

private def expr (s : String) := parseExpr (s.length + 1) s

private partial def TypeExpr.render : TypeExpr → String
  | .app n [] => n
  | .app n args => n ++ "<" ++ String.intercalate "," (args.map TypeExpr.render) ++ ">"

/-- Name and canonical argument spellings of a call, including nested types. -/
def nameArg (source : String) : Result (String × List String) := do
  if Vive.Identifier.valid source (allowHyphen := true) then return (source, [])
  let .app name args ← expr source
  return (name, args.map TypeExpr.render)

private def builtinAtom : String → Option Ty
  | "f32" => some (.fp .binary32) | "f64" => some (.fp .binary64)
  | "bool" => some .boolean | "str" => some (.host .text)
  | "word" => some .word | "u8" => some .octet | "owner" => some .owner | "span" => some .span
  | "bytes" => some .bytes | "mutbytes" => some .mutbytes | _ => none

def reservedTypeName (name : String) := (builtinAtom name).isSome || ["buffer", "slots", "compact", "ref", "slice", "mutslice"].contains name

/-- The source name, type parameters and procedure-only bounds from a header. -/
structure ProcedureName where
  name : String
  params : List String
  keyParams : List String
  orderParams : List String
  floatFamily : Bool

def declaredProc (source : String) : Result ProcedureName := do
  let (name, args) ← application source
  let binds ← args.mapM fun arg => do
    let (param, bound) ← match (arg.splitOn ":").map String.trim with
      | [n] => pure (n, "")
      | [n, "key"] => pure (n, "key")
      | [n, "ord"] => pure (n, "ord")
      | [n, "float"] => pure (n, "float")
      | _ => throw s!"expected a type parameter name, 'name:key', 'name:ord', or 'name:float', got '{arg}'"
    let n ← SourceSlots.identifier param
    if reservedTypeName n then throw s!"reserved type name '{n}'"
    return (n, bound)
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

def parseAlias (location : String) (words : List String) : Result Alias := do
  let ["type", lhs, "=", rhs] := words | throw s!"{location}: expected 'type Name<parameters> = Type'"
  let (name, params) ← declaredName lhs
  if reservedTypeName name then throw s!"{location}: reserved type name '{name}'"
  discard <| expr rhs
  return ⟨name, params, rhs, location⟩

abbrev RecordArities := List (String × Nat)

private def arity (name : String) (expected actual : Nat) : Result Unit := do
  unless actual == expected do throw s!"'{name}' expects {expected} type arguments, got {actual}"

/-- Resolve every argument in the caller's scope before entering an alias body,
    even when an alias does not use all its parameters. The source linker passes
    a record catalog; the checker can parse normalized names and check their
    declarations against the checked program separately. -/
private partial def resolve (hosts : List String) (aliases : List Alias) (records : Option RecordArities) (path : List String)
    (bound : List (String × Ty)) : TypeExpr → Result Ty
  | .app n args => do
    let ts ← args.mapM (resolve hosts aliases records path bound)
    if let some t := bound.lookup n then
      arity n 0 ts.length
      return t
    if hosts.contains n then
      arity n 0 ts.length
      return .host (.record n)
    if let some t := builtinAtom n then
      arity n 0 ts.length
      return t
    if ["buffer", "slots", "compact", "ref", "slice", "mutslice"].contains n then
      let [t] := ts | throw s!"expected {n}<type>"
      return match n with
        | "buffer" => .buf t
        | "slots" => .slots t
        | "compact" => .compact t
        | "slice" => match t with
          | .host (.record r) => .host (.slice (.record r))
          | .host .text => .host (.slice .text)
          | _ => .slice t
        | "mutslice" => .named n [t]
        | _ => .ref t
    if let some a := aliases.find? (·.name == n) then
      arity n a.params.length ts.length
      if path.contains n then throw s!"{a.location}: cyclic type alias '{n}'"
      return ← resolve hosts aliases records (n :: path) (a.params.zip ts) (← expr a.rhs)
    if let some known := records then
      let some count := known.lookup n |
        if ts.isEmpty then throw s!"unknown record '{n}'" else throw s!"unknown type constructor '{n}'"
      arity n count ts.length
    return .named n ts

private def variables (params : List String) : List (String × Ty) :=
  params.map fun n => (n, .var n)

def parseTy (params : List String) (source : String) : Result Ty := do
  resolve [] [] none [] (variables params) (← expr source)

def resolveType (aliases : List Alias) (records : RecordArities) (params : List String) (source : String) (hosts : List String := []) : Result Ty := do
  resolve hosts aliases (some records) [] (variables params) (← expr source)

def validateAliases (aliases : List Alias) (records : RecordArities) (hosts : List String := []) : Result Unit := do
  let mut seen := []
  for a in aliases do
    if seen.contains a.name then throw s!"{a.location}: duplicate type alias '{a.name}'"
    if (records.lookup a.name).isSome then throw s!"{a.location}: '{a.name}' names both a record and an alias"
    seen := a.name :: seen
  for a in aliases do
    let rhs ← expr a.rhs
    let r := resolve hosts aliases (some records) [a.name] (variables a.params) rhs
    discard <| r.mapError (fun msg => if msg.startsWith (a.location ++ ":") then msg else s!"{a.location}: {msg}")

end Vive.Core
