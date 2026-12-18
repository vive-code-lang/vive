-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.IR.TypeTraversal

/-! The checked storage and the written arguments of transparent aliases. -/
namespace Vive.Surface.Frame

private def referencedTypes (bound : List String) : Core.TypeExpr → List String
  | .integer _ => []
  | .array _ t => referencedTypes bound t
  | .app n args => if bound.contains n || (Core.TypeExpr.packed? n args).isSome then [] else
      Core.TypeExpr.nominalKey n :: args.flatMap (referencedTypes bound)

def CodeProjection.aliasInputs? : List String → Option (List String)
  | ["type",lhs,"=",ty] => do
    let args ← if lhs.back == '>' then (Core.declaredName lhs).toOption.map Prod.snd else some []
    return referencedTypes args (← (Core.TypeExpr.read ty).toOption)
  | _ => none

/-- Keep transparent applications symbolic while reading the checked
    format in a byte view. Other constructors retain their written arguments. -/
private def writtenExpr (aliases : Thunk (Except String Core.TypeScope)) (bound : List (String × Core.Ty)) :
    Core.TypeExpr → Except String Core.Ty
  | .integer d => pure (.ofIntDomain d)
  | .array n t => return .array n (← writtenExpr aliases bound t)
  | e@(.app n args) => do
    if !args.isEmpty && (n == "bytes" || n == "mutbytes") then
      return ← (← aliases.get).resolveExpr bound e
    ({} : Core.TypeScope).resolveApp bound n (← args.mapM (writtenExpr aliases bound))

def writtenType (aliases : Thunk (Except String Core.TypeScope)) (params : List String)
    (text : String) : Except String Core.Ty := do
  writtenExpr aliases (params.map fun p => (p,.var p)) (← Core.TypeExpr.read text)

/-- Retain the direct supplier while projecting the opened aggregate. -/
structure AliasProjection where
  /-- Result inference must keep a public supplier even on a forwarding link. -/
  direct : Core.Ty
  body : Core.Ty

private abbrev Projections := Std.HashMap String AliasProjection

def AliasScope.projects (ty : Core.Ty) : Bool :=
  ty.inner?.isSome || (ty matches .named _ (_ :: _))

private def aliasLink (scope : Core.TypeScope) (decl : Option Core.TypeExpr) : Bool :=
  if let some (.app n _) := decl then (scope.alias? n).isSome else false

/-- Share each symbolic body across forward declarations before
    substituting the caller's arguments. -/
private def projectionBody? (scope : Core.TypeScope) (decls : Std.HashMap String Core.TypeExpr) :
    String → List String → Projections → Option (Core.Ty × Projections) :=
  symbolic
where
  symbolic (name : String) (params : List String) (cache : Projections) : Option (Core.Ty × Projections) := do
    if let some decl := cache[name]? then return (decl.body,cache)
    let rhs ← decls[name]?
    let bindings := params.map fun p => (p,Core.Ty.var p)
    let raw ← (writtenExpr (.pure (.ok scope)) bindings rhs).toOption
    let (t,cache) ← root raw cache
    return (t,cache.insert name ⟨raw,t⟩)
  partial_fixpoint
  root (ty : Core.Ty) (cache : Projections) : Option (Core.Ty × Projections) := do
    let .named n args := ty | return (ty,cache)
    let some (ps,body) := scope.alias? n | return (ty,cache)
    let bindings := ps.zip args
    if let .var p := body then return ← root (← bindings.lookup p) cache
    unless AliasScope.projects body || aliasLink scope decls[n]? do return (ty,cache)
    let (t,cache) ← symbolic n ps cache
    return (t.subst bindings,cache)
  partial_fixpoint

private def projectedBodies (scope : Core.TypeScope) (aliases : List Core.Alias) : Projections :=
  let decls := aliases.foldl (fun (ds : Std.HashMap String Core.TypeExpr) a =>
    match a.rhs with
    | .expression e => ds.insert a.name e
    | .concrete _ => ds) {}
  scope.foldAliases (fun cache name (params,ty) =>
    if AliasScope.projects ty || aliasLink scope decls[name]? then ((projectionBody? scope decls name params cache).map Prod.snd).getD cache
    else cache) {}

/-- Share the checked storage and outer constructors. -/
structure AliasScope where
  resolved : Thunk (Except String Core.TypeScope)
  projected : Thunk (Std.HashMap String AliasProjection)
  arity? : String → Option Nat

abbrev AliasScope.get (s : AliasScope) := s.resolved.get

/-- Preserve public nominal identities while crossing private aliases.
    An optimized storage projection can skip an exposed intermediate name. -/
private def publicTerm? (aliases : AliasScope) (visible : String → Bool) (ty : Core.Ty) :
    Option Core.Ty := do
  if let .named n args := ty then
    unless visible n do
      if let some (params,body) := aliases.get.toOption.bind (·.alias? n) then
        let next := (aliases.projected.get[n]?).elim body (·.direct)
        return ← publicTerm? aliases visible (next.subst (params.zip args))
    return .named n (← args.mapM (publicTerm? aliases visible))
  if let some inner := ty.inner? then
    return ty.withInner (← publicTerm? aliases visible inner)
  return ty
partial_fixpoint

def AliasScope.publicTy (aliases? : Option AliasScope) (visible : String → Bool) (ty : Core.Ty) :=
  (aliases?.bind fun scope => publicTerm? scope visible ty).getD ty

def AliasScope.prepare (parsed : Thunk (Except String (List Core.Alias))) (hosts : List String)
    (arity? : String → Option Nat) : AliasScope :=
  let resolved := Thunk.mk fun _ => parsed.get.bind fun aliases => Core.TypeScope.ofHeaders aliases hosts
  let projected := Thunk.mk fun _ =>
    match resolved.get, parsed.get with
    | .ok scope, .ok aliases => projectedBodies scope aliases
    | _, _ => {}
  {resolved,projected,arity?}

end Vive.Surface.Frame
