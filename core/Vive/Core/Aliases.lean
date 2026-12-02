import Vive.Core.IR.Declarations
import Vive.SourceSlots

namespace Vive.Core

inductive TypeExpr where
  | array (count : Nat) (elem : TypeExpr)
  | integer (d : IntDomain)
  | app (name : String) (args : List TypeExpr)
  deriving Inhabited

structure Alias where
  name : String
  params : List String
  rhs : TypeExpr
  location : String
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

def typeApplication (source : String) : Result (String × List String) := do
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
    let (name, args) ← typeApplication source
    if name == "array" then
      let [elem,size] := args | throw "expected array<type,count>"
      let some n := size.toNat? | throw "array length must be a positive integer"
      if n == 0 then throw "array length must be a positive integer"
      return .array n (← parseExpr fuel elem)
    if name == "range" && !args.isEmpty then return .integer (← IntDomain.parseRange args)
    return .app name (← args.mapM (parseExpr fuel))

private def expr (s : String) := parseExpr (s.length + 1) s

private partial def TypeExpr.render : TypeExpr → String
  | .array n elem => s!"array<{elem.render},{n}>"
  | .integer d => d.spelling
  | .app n [] => n
  | .app n args => n ++ "<" ++ String.intercalate "," (args.map TypeExpr.render) ++ ">"

/-- Name and canonical argument spellings of a call, including nested types. -/
def nameArg (source : String) : Result (String × List String) := do
  if Vive.Identifier.valid source (allowHyphen := true) then return (source, [])
  let .app name args ← expr source | throw "expected a procedure name"
  return (name, args.map TypeExpr.render)

private def builtinAtom : String → Option Ty
  | "f32" => some (.fp .binary32) | "f64" => some (.fp .binary64)
  | "bool" => some .boolean | "str" => some (.host .text)
  | "word" => some .word | "u8" => some .octet | "owner" => some .owner | "span" => some .span
  | "bytes" => some .bytes | "mutbytes" => some .mutbytes
  | n => (IntRep.ofName? n).map fun r => .integer (.full r)

def reservedTypeName (name : String) := (builtinAtom name).isSome || ["view","mutview","array","range", "destinations","destination","cell", "buffer", "slots", "compact", "ref", "slice", "mutslice"].contains name

/-- The source name, type parameters and procedure-only bounds from a header. -/
structure ProcedureName where
  name : String
  params : List String
  keyParams : List String
  orderParams : List String
  floatFamily : Bool

def declaredProc (source : String) : Result ProcedureName := do
  let (name, args) ← typeApplication source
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
  return ⟨name, params, ← expr rhs, location⟩

abbrev RecordArities := List (String × Nat)

private def arity (name : String) (expected actual : Nat) : Result Unit := do
  unless actual == expected do throw s!"'{name}' expects {expected} type arguments, got {actual}"

/-- A prepared alias has been validated in its own binder scope. -/
private abbrev Aliases := Std.HashMap String (List String × Ty)

structure TypeScope where
  private aliases : Aliases := {}
  private records : Option (Std.HashMap String Nat) := none
  private hosts : Std.HashSet String := {}
  deriving Inhabited

/-- Normalize after substitution. A scalar type variable can specialize to a
    host record, whose slice has a distinct checked representation. -/
private def sliceType : Ty → Ty
  | .host (.record n) => .host (.slice (.record n))
  | .host .text => .host (.slice .text)
  | other => .slice other

private partial def instantiate (bindings : List (String × Ty)) : Ty → Ty
  | .var n => (bindings.lookup n).getD (.var n)
  | .named n args => .named n (args.map (instantiate bindings))
  | .view w e => .view w (instantiate bindings e)
  | .array n e => .array n (instantiate bindings e)
  | .destinations e => .destinations (instantiate bindings e)
  | .destination e => .destination (instantiate bindings e)
  | .cell e => .cell (instantiate bindings e)
  | .buf e => .buf (instantiate bindings e)
  | .slots e => .slots (instantiate bindings e)
  | .compact e => .compact (instantiate bindings e)
  | .ref e => .ref (instantiate bindings e)
  | .slice e => sliceType (instantiate bindings e)
  | other => other

private def resolveApp (scope : TypeScope) (bound : List (String × Ty)) (n : String) (ts : List Ty) : Result Ty := do
  if let some t := bound.lookup n then
    arity n 0 ts.length
    return t
  if scope.hosts.contains n then
    arity n 0 ts.length
    return .host (.record n)
  if let some t := builtinAtom n then
    arity n 0 ts.length
    return t
  if ["view","mutview","destinations","destination","cell","buffer","slots","compact","ref","slice","mutslice"].contains n then
    let [t] := ts | throw s!"expected {n}<type>"
    return match n with
      | "view" => .view false t | "mutview" => .view true t
      | "destinations" => .destinations t | "destination" => .destination t
      | "cell" => .cell t | "buffer" => .buf t | "slots" => .slots t | "compact" => .compact t
      | "slice" => sliceType t | "mutslice" => .named n [t] | _ => .ref t
  if let some (params,template) := scope.aliases[n]? then
    arity n params.length ts.length
    return if params.isEmpty then template else instantiate (params.zip ts) template
  if let some records := scope.records then
    let some count := records[n]? |
      if ts.isEmpty then throw s!"unknown record '{n}'" else throw s!"unknown type constructor '{n}'"
    arity n count ts.length
  return .named n ts

private partial def TypeScope.resolveExpr (scope : TypeScope) (bound : List (String × Ty)) : TypeExpr → Result Ty
  | .array n elem => return .array n (← scope.resolveExpr bound elem)
  | .integer d => pure (.ofIntDomain d)
  | .app n args => do resolveApp scope bound n (← args.mapM (scope.resolveExpr bound))

def TypeScope.resolve (scope : TypeScope) (params : List String) (source : String) : Result Ty := do
  scope.resolveExpr (params.map fun n => (n,.var n)) (← expr source)

def parseTy (params : List String) (source : String) : Result Ty :=
  ({} : TypeScope).resolve params source

/-- Resolve definitions depth first, retaining completed symbolic bodies.
    Argument expressions are validated even for unused formals. -/
private partial def TypeScope.bindAliases (scope : TypeScope) (aliases : List Alias) : Result TypeScope := do
  let mut declarations : Std.HashMap String Alias := {}
  for a in aliases do
    if declarations.contains a.name then throw s!"{a.location}: duplicate type alias '{a.name}'"
    if scope.records.any (·.contains a.name) then throw s!"{a.location}: '{a.name}' names both a record and an alias"
    declarations := declarations.insert a.name a
  let mut result := scope
  for a in aliases do
    result ← (visit declarations {} result a).mapError fun msg =>
      if msg.startsWith (a.location ++ ":") then msg else s!"{a.location}: {msg}"
  return result
where
  visit (decls : Std.HashMap String Alias) (active : Std.HashSet String) (scope : TypeScope) (a : Alias) : Result TypeScope := do
    if scope.aliases.contains a.name then return scope
    if active.contains a.name then throw s!"{a.location}: cyclic type alias '{a.name}'"
    let bound := a.params.map fun n => (n,Ty.var n)
    let (body, scope) ← bodyAt decls (active.insert a.name) bound a.rhs scope
    return {scope with aliases := scope.aliases.insert a.name (a.params,body)}
  bodyAt (decls : Std.HashMap String Alias) (active : Std.HashSet String) (bound : List (String × Ty))
      (node : TypeExpr) (scope : TypeScope) : Result (Ty × TypeScope) := do
    if let .array n elem := node then
      let (t,scope) ← bodyAt decls active bound elem scope
      return (.array n t, scope)
    if let .integer d := node then return (.ofIntDomain d,scope)
    let .app n args := node | throw "expected type application"
    let mut scope := scope
    let mut ts := #[]
    for arg in args do
      let (t,next) ← bodyAt decls active bound arg scope
      scope := next
      ts := ts.push t
    if (bound.lookup n).isNone && !scope.hosts.contains n then
      if let some a := decls[n]? then
        arity n a.params.length ts.size
        scope ← visit decls active scope a
    return (← resolveApp scope bound n ts.toList,scope)

/-- During header elaboration, nominal declarations are still open. Unfold
    aliases with the same substitution and binder rules as final admission. -/
def TypeScope.ofAliases (aliases : List Alias) : Result TypeScope :=
  ({} : TypeScope).bindAliases aliases

def TypeScope.prepare (aliases : List Alias) (records : RecordArities) (hosts : List String) : Result TypeScope :=
  ({records := some (.ofList records.reverse), hosts := .ofList hosts} : TypeScope).bindAliases aliases

end Vive.Core
