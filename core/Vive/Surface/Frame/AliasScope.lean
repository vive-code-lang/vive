-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.IR.TypeTraversal

/-! The checked storage and the written arguments of transparent aliases. -/
namespace Vive.Surface.Frame

private abbrev Projections := Std.HashMap String Core.Ty

/-- Open checked aliases at the root. A field or element keeps
    arguments absent from storage. Share each symbolic body across
    forward declarations before substituting the caller's arguments. -/
private def projectionBody? (scope : Core.TypeScope) (decls : Std.HashMap String Core.TypeExpr) :
    String → List String → Projections → Option (Core.Ty × Projections) :=
  symbolic
where
  symbolic (name : String) (params : List String) (cache : Projections) : Option (Core.Ty × Projections) := do
    if let some t := cache[name]? then return (t,cache)
    let rhs ← decls[name]?
    let bindings := params.map fun p => (p,Core.Ty.var p)
    let raw ← (({} : Core.TypeScope).resolveExpr bindings rhs).toOption
    let (t,cache) ← root raw cache
    return (t,cache.insert name t)
  partial_fixpoint
  root (ty : Core.Ty) (cache : Projections) : Option (Core.Ty × Projections) := do
    let .named n args := ty | return (ty,cache)
    let some (ps,body) := scope.alias? n | return (ty,cache)
    let bindings := ps.zip args
    if let .var p := body then return ← root (← bindings.lookup p) cache
    let (t,cache) ← symbolic n ps cache
    return (t.subst bindings,cache)
  partial_fixpoint

private def projects (ty : Core.Ty) :=
  ty matches .array .. | .view .. | .slice .. | .ref .. | .buf .. | .cell .. | .slots .. | .named _ (_ :: _)

private def projectedBodies (scope : Core.TypeScope) (aliases : List Core.Alias) : Projections :=
  let decls := aliases.foldl (fun (ds : Std.HashMap String Core.TypeExpr) a =>
    match a.rhs with
    | .expression e => ds.insert a.name e
    | .concrete _ => ds) {}
  scope.foldAliases (fun cache name (params,ty) =>
    if projects ty then ((projectionBody? scope decls name params cache).map Prod.snd).getD cache
    else cache) {}

/-- Share the checked storage, outer constructors and omitted parameter names. -/
structure AliasScope where
  resolved : Thunk (Except String Core.TypeScope)
  projected : Thunk (Std.HashMap String Core.Ty)
  erasing : Thunk (Std.HashSet String) := Thunk.mk fun _ => resolved.get.toOption.elim {} fun scope =>
    scope.foldAliases (fun ns name (ps,ty) =>
      if ps.any (fun p => !ty.anyTerm (· == .var p)) then ns.insert name else ns) {}

abbrev AliasScope.get (s : AliasScope) := s.resolved.get

def AliasScope.prepare (parsed : Thunk (Except String (List Core.Alias))) (hosts : List String) : AliasScope :=
  let resolved := Thunk.mk fun _ => parsed.get.bind fun aliases => Core.TypeScope.ofHeaders aliases hosts
  let projected := Thunk.mk fun _ =>
    match resolved.get, parsed.get with
    | .ok scope, .ok aliases => projectedBodies scope aliases
    | _, _ => {}
  {resolved,projected}

private def AliasScope.outer (s : AliasScope) (scope : Core.TypeScope) : Core.Ty → Core.Ty
  | t@(.named n args) => match scope.alias? n with
    | some (ps, .var p) => ((ps.zip (args.map (s.outer scope))).lookup p).getD t
    | some (ps,_) => (s.projected.get[n]?).elim t (·.subst (ps.zip args))
    | _ => t
  | t => t

def AliasScope.loan? (s : AliasScope) (scope : Core.TypeScope) (ty : Core.Ty) : Option Core.Ty :=
  match s.outer scope ty with
  | t@(.ref _) => some t
  | _ => none

/-- A sequence can itself sit behind a shared loan. -/
def AliasScope.parent (s : AliasScope) (scope : Core.TypeScope) (ty : Core.Ty) :=
  match s.outer scope ty with
  | .ref item => Core.Ty.ref (s.outer scope item)
  | t => t

/-- Match the outer aggregate and its written arguments. A bare loan
    parameter receives the complete referent, including its alias. -/
def AliasScope.inputs? (s : AliasScope) (scope : Core.TypeScope) (storage formal actual : Core.Ty) :
    Option (Core.Ty × Core.Ty) := do
  guard (projects storage)
  let target := s.parent scope formal
  let value := if target matches .ref (.var _) then s.outer scope actual else s.parent scope actual
  return (target,value)

end Vive.Surface.Frame
