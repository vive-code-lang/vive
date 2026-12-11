import Vive.Analysis.ResultOrder
import Vive.Core.TypeSyntax

namespace Vive.Core

/-- An indexed interpretation starts at byte zero. A literal offset instead
    selects one scalar and checks that field when it is accessed. -/
structure PackedField where
  format : PackedFormat
  offset : Option Nat

private def PackedField.parse (text : String) : Result (String × PackedField) := do
  let [name,spec] := text.splitOn ":" | throw "expected a named packed field"
  let name ← SourceSlots.identifier name
  if ["len","bytes","stride"].contains name || (PackedFormat.scalar? name).isSome then
    throw s!"reserved packed field '{name}'"
  let (layout,offset) ← match spec.splitOn "[" with
    | [fmt] => pure (fmt,none)
    | [fmt,n] => do
      unless n.endsWith "]" do throw "expected ']' after the byte offset"
      let some i := (n.dropRight 1).toNat? | throw s!"expected a byte offset for '{name}'"
      unless i < 2^64 do throw s!"byte offset for '{name}' exceeds the word range"
      pure (fmt,some i)
    | _ => throw "expected one byte offset"
  let some fmt := PackedFormat.scalar? layout | throw s!"unknown packed format '{layout}'"
  return (name,⟨fmt,offset⟩)

abbrev PackedFields := Std.HashMap String PackedField

def packedDeclaration (name : String) (entries : List String) : Result (PackedName × PackedFields) := do
  let name ← SourceSlots.identifier name
  if reservedTypeName name || (PackedFormat.scalar? name).isSome then throw s!"reserved name '{name}'"
  let some id := PackedName.ofDeclaration? name | throw s!"invalid layout name '{name}'"
  if entries.isEmpty then throw s!"packed layout '{name}' needs a field"
  let mut fields : PackedFields := {}
  for entry in entries do
    let (key,field) ← PackedField.parse entry
    if fields.contains key then throw s!"duplicate field '{key}' in packed layout '{name}'"
    fields := fields.insert key field
  return (id,fields)

structure Alias where
  name : String
  params : List String
  rhs : TypeExpr
  location : String
  packet? : Option PackedName := none
  deriving Inhabited

private def aliasHeader (words : List String) : Result (List String × Option PackedName) := do
  let "type" :: name :: "packed" :: fields := words | return (words,none)
  let (key,_) ← packedDeclaration name fields
  return (["type",name,"=","bytes"],some key)

def parseAlias (location : String) (words : List String) : Result Alias := do
  let (words,packet) ← aliasHeader words
  let ["type", lhs, "=", rhs] := words | throw s!"{location}: expected 'type Name<parameters> = Type'"
  let (name, params) ← declaredName lhs
  if reservedTypeName name then throw s!"{location}: reserved type name '{name}'"
  return ⟨name, params, ← TypeExpr.read rhs, location,packet⟩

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

/-- The prepared symbolic body associated with an alias name. -/
abbrev TypeScope.alias? (scope : TypeScope) (n : String) : Option (List String × Ty) := scope.aliases[n]?

/-- Normalize after substitution. A scalar type variable can specialize to a
    host record, whose slice has a distinct checked representation. -/
private def sliceType : Ty → Ty
  | .host (.record n) => .host (.slice (.record n))
  | .host .text => .host (.slice .text)
  | other => .slice other

def TypeScope.instantiate (bindings : List (String × Ty)) : Ty → Ty
  | .var n => (bindings.lookup n).getD (.var n)
  | .named n args => .named n (args.map (instantiate bindings))
  | .view w e => .view w (instantiate bindings e)
  | .array n e => .array n (instantiate bindings e)
  | .arrayPrefix n e => .arrayPrefix n (instantiate bindings e)
  | .destinations e => .destinations (instantiate bindings e)
  | .destination e => .destination (instantiate bindings e)
  | .cell e => .cell (instantiate bindings e)
  | .buf e => .buf (instantiate bindings e)
  | .slots e => .slots (instantiate bindings e)
  | .compact e => .compact (instantiate bindings e)
  | .ref e => .ref (instantiate bindings e)
  | .slice e => sliceType (instantiate bindings e)
  | other => other

/-- Resolve a declared layout alias under either byte-view constructor. -/
def TypeScope.packetInput? (scope : TypeScope) (name : String) (ts : List Ty) : Option PackedName := do
  guard (name == "bytes" || name == "mutbytes")
  let [.packedBytes false (.packet id)] := ts | none
  guard (scope.aliases.contains (id.val))
  return id

def TypeScope.resolveApp (scope : TypeScope) (bound : List (String × Ty)) (n : String) (ts : List Ty) : Result Ty := do
  if let some t := bound.lookup n then
    arity n 0 ts.length
    return t
  if scope.hosts.contains n then
    arity n 0 ts.length
    return .host (.record n)
  if let some id := scope.packetInput? n ts then return .packedBytes (n == "mutbytes") (.packet id)
  if let some t := TypeExpr.builtinAtom n then
    arity n 0 ts.length
    return t
  if n == "array" then
    let [.array count elem] := ts | throw "expected a fixed array for a prefix"
    return .arrayPrefix count elem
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

def TypeScope.resolveExpr (scope : TypeScope) (bound : List (String × Ty)) : TypeExpr → Result Ty
  | .array n elem => return .array n (← scope.resolveExpr bound elem)
  | .integer d => pure (.ofIntDomain d)
  | .app n args => match TypeExpr.packed? n args with
    | some fmt => pure (.packedBytes fmt.1 fmt.2)
    | none => do scope.resolveApp bound n (← args.mapM (scope.resolveExpr bound))

def TypeScope.resolve (scope : TypeScope) (params : List String) (source : String) : Result Ty := do
  scope.resolveExpr (params.map fun n => (n,.var n)) (← TypeExpr.read source)

def parseTy (params : List String) (source : String) : Result Ty :=
  ({} : TypeScope).resolve params source

open scoped Vive.Analysis.ResultOrder

/-- Resolve definitions depth first, retaining completed symbolic bodies.
    Argument expressions are validated even for unused formals. -/
def TypeScope.bindAliases (scope : TypeScope) (aliases : List Alias) : Result TypeScope := do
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
    if let some id := a.packet? then
      return {scope with aliases := scope.aliases.insert a.name ([],.packedBytes false (.packet id))}
    let bound := a.params.map fun n => (n,Ty.var n)
    let (body, scope) ← bodyAt decls (active.insert a.name) bound a.rhs scope
    return {scope with aliases := scope.aliases.insert a.name (a.params,body)}
  partial_fixpoint
  bodyAt (decls : Std.HashMap String Alias) (active : Std.HashSet String) (bound : List (String × Ty))
      (node : TypeExpr) (scope : TypeScope) : Result (Ty × TypeScope) := do
    if let .array n elem := node then
      let (t,scope) ← bodyAt decls active bound elem scope
      return (.array n t, scope)
    if let .integer d := node then return (.ofIntDomain d,scope)
    let .app n args := node | throw "expected type application"
    if let some fmt := TypeExpr.packed? n args then return (.packedBytes fmt.1 fmt.2,scope)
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
    return (← scope.resolveApp bound n ts.toList,scope)

  partial_fixpoint

/-- During header elaboration, nominal declarations are still open. Unfold
    aliases with the same substitution and binder rules as final admission. -/
def TypeScope.ofHeaders (aliases : List Alias) (hosts : List String) : Result TypeScope :=
  ({hosts := .ofList hosts} : TypeScope).bindAliases aliases

def TypeScope.prepare (aliases : List Alias) (records : RecordArities) (hosts : List String) : Result TypeScope :=
  ({records := some (.ofList records.reverse), hosts := .ofList hosts} : TypeScope).bindAliases aliases

end Vive.Core
