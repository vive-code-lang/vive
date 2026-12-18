import Vive.Analysis.ResultOrder
import Vive.Core.Result.Location
import Vive.Core.TypeSyntax
import Vive.Core.IR.TypeTraversal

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
  let name ← SourceSlots.declaration name
  if reservedTypeName name || (PackedFormat.scalar? name).isSome then throw s!"reserved name '{name}'"
  let some id := PackedName.ofDeclaration? name | throw s!"invalid layout name '{name}'"
  if entries.isEmpty then throw s!"packed layout '{name}' needs a field"
  let mut fields : PackedFields := {}
  for entry in entries do
    let (key,field) ← PackedField.parse entry
    if fields.contains key then throw s!"duplicate field '{key}' in packed layout '{name}'"
    fields := fields.insert key field
  return (id,fields)

/-- The header pass resolves integer literals and both endpoint conventions.
    Keep the name in the slot type, including through transparent aliases. -/
def IntType.declared (name : String) : List String → Result IntType
  | [ty] => do
    let some rep := IntRep.ofName? ty | throw s!"expected an integer type, found '{ty}'"
    return .fixed name rep
  | [first,"..=",last] => do
    let some lo := decimalInt? first | throw "expected an integer lower bound"
    let some hi := decimalInt? last | throw "expected an integer upper bound"
    IntType.bounded name lo hi
  | _ => throw s!"expected the integer type or bounds of '{name}'"

inductive AliasTarget where
  | expression (rhs : TypeExpr)
  | concrete (ty : Ty)
  deriving Inhabited

structure Alias where
  name : String
  params : List String
  rhs : AliasTarget
  location : String
  deriving Inhabited

def parseAlias (location : String) : List String → Result Alias
  | "type" :: name :: "packed" :: fields => do
    let (id,_) ← packedDeclaration name fields
    return ⟨name,[],.concrete (.packedBytes false (.packet id)),location⟩
  | "domain" :: name :: "=" :: spec => do
    let n ← SourceSlots.declaration name
    if reservedTypeName n then throw s!"{location}: reserved type name '{n}'"
    return ⟨n,[],.concrete (.integer (← IntType.declared n spec)),location⟩
  | ["type",lhs,"=",rhs] => do
    let (name,params) ← declaredName lhs
    if reservedTypeName name then throw s!"{location}: reserved type name '{name}'"
    return ⟨name,params,.expression (← TypeExpr.read rhs),location⟩
  | _ => throw s!"{location}: expected 'type Name<parameters> = Type'"

abbrev RecordArities := List (String × Nat)

private def arity (name : String) (expected actual : Nat) : Result Unit := do
  unless actual == expected do throw s!"'{name}' expects {expected} type arguments, got {actual}"

/-- A prepared alias has been validated in its own binder scope. -/
private abbrev Aliases := Std.HashMap String (List String × Ty)

structure TypeScope where
  private aliases : Aliases := {}
  private records : Option (String → Option Nat) := none
  private hosts : Std.HashSet String := {}
  deriving Inhabited

/-- Close nominal applications using the declarations of the active scope. -/
def TypeScope.withRecords (scope : TypeScope) (arity? : String → Option Nat) :=
  {scope with records := some arity?}

/-- The prepared symbolic body associated with an alias name. -/
abbrev TypeScope.alias? (scope : TypeScope) (n : String) : Option (List String × Ty) := scope.aliases[n]?

@[inline] def TypeScope.foldAliases (scope : TypeScope) (f : α → String → List String × Ty → α) (init : α) : α :=
  scope.aliases.fold f init

/-- Resolve a declared layout alias under either byte-view constructor. -/
def TypeScope.packetInput? (scope : TypeScope) (name : String) (ts : List Ty) : Option PackedName := do
  guard (name == "bytes" || name == "mutbytes")
  let [.packedBytes false (.packet id)] := ts | none
  guard (scope.aliases.contains (id.val))
  return id

def TypeExpr.parameterPrefix := "#`param_"
def TypeExpr.nominalPrefix := "#`nominal_"

@[inline] def TypeExpr.nominalName? (n : String) : Option String :=
  if n.front == '#' && n.get ⟨2⟩ == 'n' then (n.dropPrefix? nominalPrefix).map (·.toString) else none

/-- A protected spelling bypasses variable lookup. Use the declared
    name for the resulting type, even before the full layout is known. -/
@[inline] def TypeExpr.nominalKey (n : String) := (nominalName? n).getD n

def TypeScope.resolveApp (scope : TypeScope) (bound : List (String × Ty)) (n : String) (ts : List Ty) : Result Ty := do
  if let some t := bound.lookup n then
    arity n 0 ts.length
    return t
  let n := if bound.isEmpty then n else TypeExpr.nominalKey n
  if scope.hosts.contains n then
    arity n 0 ts.length
    return .host (.record n)
  if let some id := scope.packetInput? n ts then return .packedBytes (n == "mutbytes") (.packet id)
  if let some t := TypeExpr.builtinAtom n then
    (arity n 0 ts.length).mapError fun why =>
      match n,ts with
      | "bytes",[layout] | "mutbytes",[layout] => s!"unknown byte layout '{layout.spelling}'"
      | _,_ => why
    return t
  if n == "array" then
    let [.array count elem] := ts | throw "expected a fixed array for a prefix"
    return .arrayPrefix count elem
  if let some make := TypeExpr.builtinUnary n then
    let [t] := ts | throw s!"expected {n}<type>"
    return make t
  if let some (params,template) := scope.aliases[n]? then
    arity n params.length ts.length
    return if params.isEmpty then template else template.subst (params.zip ts) (expand := true)
  if let some records := scope.records then
    let some count := records n |
      if let some p := n.dropPrefix? TypeExpr.parameterPrefix then
        throw s!"No type named '{p}' in the defining scope. Import it where it is used. Declare '{p}' as a type parameter if the procedure is generic."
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

/-- A builtin spelling is a nullary application. Use the full
    resolver for names shadowed by a host or bound parameter. -/
private def resolveBuiltin (scope : TypeScope) (params : List String) (source : String) : Result Ty := do
  if let some t := TypeExpr.builtinAtom source then
    unless params.contains source || scope.hosts.contains source do return t
  scope.resolve params source

/-- Builtins parse as unmarked names without arguments and render unchanged. -/
theorem TypeExpr.builtinAtom_name (h : TypeExpr.builtinAtom n = some t) :
    TypeExpr.read n = .ok (.app n []) ∧ TypeExpr.nominalKey n = n ∧ t.spelling = n := by
  unfold TypeExpr.builtinAtom at h
  split at h <;> (try unfold IntRep.byName? at h) <;> split at h
  all_goals cases h <;> simp +decide [TypeExpr.read,TypeExpr.parse,typeApplication,SourceSlots.symbolEnd?,
    Identifier.prefixEnd?,Text.scan,Substring.takeWhileAux,bind,Except.bind,Ty.ofIntDomain,Ty.spelling,Ty.spell] <;> constructor <;> rfl

@[csimp] private theorem resolveBuiltin_eq : TypeScope.resolve = resolveBuiltin := by
  funext scope params n
  unfold resolveBuiltin
  split
  · rename_i t atom
    split
    · rfl
    rename_i fresh
    simp only [Bool.or_eq_true,not_or,List.contains_iff_mem] at fresh
    have unbound : (params.map fun p => (p,Ty.var p)).lookup n = none := by
      simp
      rintro _ mem rfl
      exact fresh.1 mem
    obtain ⟨read,key,_⟩ := TypeExpr.builtinAtom_name atom
    have empty : TypeExpr.packed? n [] = none ∧ scope.packetInput? n [] = none := by
      unfold TypeExpr.packed? TypeScope.packetInput?
      cases (n == "bytes" || n == "mutbytes") <;> exact ⟨rfl,rfl⟩
    simp only [TypeScope.resolve,read,bind,Except.bind,TypeScope.resolveExpr,empty.1,List.mapM_nil]
    change scope.resolveApp (params.map fun n => (n,.var n)) n [] = _
    unfold TypeScope.resolveApp
    simp only [key,ite_self,unbound,if_neg fresh.2,empty.2,atom]
    rfl
  · rfl

def parseTy (params : List String) (source : String) : Result Ty :=
  ({} : TypeScope).resolve params source

open scoped Vive.Analysis.ResultOrder

/-- Resolve definitions depth first, retaining completed symbolic bodies.
    Transparent applications retain every parameter in the expanded type. -/
def TypeScope.bindAliases (scope : TypeScope) (aliases : List Alias) : Result TypeScope := do
  let mut declarations : Std.HashMap String Alias := {}
  for a in aliases do
    if declarations.contains a.name then throw s!"{a.location}: duplicate type alias '{a.name}'"
    if scope.records.any (fun arity? => (arity? a.name).isSome) then throw s!"{a.location}: '{a.name}' names both a record and an alias"
    declarations := declarations.insert a.name a
  let mut result := scope
  for a in aliases do
    result ← problemAt a.location (visit declarations {} result a)
  return result
where
  visit (decls : Std.HashMap String Alias) (active : Std.HashSet String) (scope : TypeScope) (a : Alias) : Result TypeScope := do
    if scope.aliases.contains a.name then return scope
    if active.contains a.name then throw s!"{a.location}: cyclic type alias '{a.name}'"
    let (body,scope) ← match a.rhs with
      | .concrete ty => pure (ty,scope)
      | .expression rhs =>
        let bound := a.params.map fun n => (n,Ty.var n)
        bodyAt decls (active.insert a.name) bound rhs scope
    if let some p := a.params.find? (fun p => !body.anyTerm (· == .var p)) then
      throw s!"type alias '{a.name}' erases parameter '{p}'. Supply the type at the operation or use a nominal type for a distinct tag."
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
      let key := TypeExpr.nominalKey n
      if let some a := decls[key]? then
        arity key a.params.length ts.size
        scope ← visit decls active scope a
    return (← scope.resolveApp bound n ts.toList,scope)

  partial_fixpoint

/-- During header elaboration, nominal declarations are still open. Unfold
    aliases with the same substitution and binder rules as final admission. -/
def TypeScope.ofHeaders (aliases : List Alias) (hosts : List String) : Result TypeScope :=
  ({hosts := .ofList hosts} : TypeScope).bindAliases aliases

def TypeScope.prepare (aliases : List Alias) (records : RecordArities) (hosts : List String) : Result TypeScope :=
  let arities := Std.HashMap.ofList records.reverse
  ({records := some (arities[·]?), hosts := .ofList hosts} : TypeScope).bindAliases aliases

end Vive.Core
