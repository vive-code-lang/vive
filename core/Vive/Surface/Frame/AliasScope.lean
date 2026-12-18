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

/-- Keep the next alias target for matching. Share the opened
    aggregate for field and element projections. -/
structure AliasProjection where
  /-- Result inference must keep a public supplier even on a forwarding link. -/
  direct : Core.Ty
  next : Core.Ty
  body : Core.Ty
  applied : Bool

private abbrev Projections := Std.HashMap String AliasProjection

def AliasScope.projects (ty : Core.Ty) : Bool :=
  ty.inner?.isSome || (ty matches .named _ (_ :: _))

private def aliasLink (scope : Core.TypeScope) (decl : Option Core.TypeExpr) : Bool :=
  if let some (.app n _) := decl then (scope.alias? n).isSome else false

/-- Open checked aliases at the root. A field or element keeps
    arguments absent from storage. Share each symbolic body across
    forward declarations before substituting the caller's arguments. -/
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
    -- Collapse a link only when it forwards every argument in order.
    let next := match raw with
      | .named n args => match scope.alias? n, (cache[n]?).map AliasProjection.next with
        | some (ps,_), some (.named parent xs) =>
          if xs == ps.map Core.Ty.var then Core.Ty.named parent args else raw
        | _,_ => raw
      | _ => raw
    -- Forwarding a plain name adds no type arguments.
    let applied := match raw with
      | .named n [] => (cache[n]?).any (·.applied)
      | _ => true
    return (t,cache.insert name ⟨raw,next,t,applied⟩)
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

/-- Share the checked storage, outer constructors and omitted parameter names. -/
structure AliasScope where
  resolved : Thunk (Except String Core.TypeScope)
  projected : Thunk (Std.HashMap String AliasProjection)
  members : Thunk (Except String Core.TypeScope)
  erasing : Thunk (Std.HashSet String) := Thunk.mk fun _ => resolved.get.toOption.elim {} fun scope =>
    scope.foldAliases (fun ns name (ps,ty) =>
      if ps.any (fun p => !ty.anyTerm (· == .var p)) then ns.insert name else ns) {}
  erasesFloat : Thunk Bool := Thunk.mk fun _ =>
    resolved.get.toOption.any fun scope => erasing.get.any fun name =>
      scope.alias? name matches some (_, .fp _) | some (_, .var _)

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

def AliasScope.hasArguments (s : Option AliasScope) (ty : String) :=
  ty.back == '>' || s.any fun scope => (scope.projected.get[ty]?).any (·.applied)

def AliasScope.prepare (parsed : Thunk (Except String (List Core.Alias))) (hosts : List String)
    (arity? : String → Option Nat) : AliasScope :=
  let resolved := Thunk.mk fun _ => parsed.get.bind fun aliases => Core.TypeScope.ofHeaders aliases hosts
  let projected := Thunk.mk fun _ =>
    match resolved.get, parsed.get with
    | .ok scope, .ok aliases => projectedBodies scope aliases
    | _, _ => {}
  -- Headers permit forward references. Type members can fold before
  -- admission, so resolve their arguments against declared arities.
  let members := resolved.map fun types => types.map (·.withRecords arity?)
  {resolved,projected,members}

private def AliasScope.outer (s : AliasScope) (scope : Core.TypeScope) : Core.Ty → Core.Ty
  | t@(.named n args) => match scope.alias? n with
    | some (ps, .var p) => ((ps.zip (args.map (s.outer scope))).lookup p).getD t
    | some (ps,_) => (s.projected.get[n]?).elim t (·.body.subst (ps.zip args))
    | _ => t
  | t => t

/-- Reborrow an existing loan. For an implicit borrow, keep the written
    referent so matching can recover arguments omitted by its storage. -/
def AliasScope.asLoan (s : AliasScope) (scope : Core.TypeScope) (ty : Core.Ty) : Core.Ty :=
  match s.outer scope ty with
  | existing@(.ref _) => existing
  | _ => .ref ty

/-- A sequence can itself sit behind a shared loan. -/
def AliasScope.parent (s : AliasScope) (scope : Core.TypeScope) (ty : Core.Ty) :=
  match s.outer scope ty with
  | .ref item => Core.Ty.ref (s.outer scope item)
  | t => t

/-- A link to an applied alias may carry parameters omitted by a
    later link. Meet at the nearest shared name before opening it. -/
private def AliasScope.chain? (s : AliasScope) (scope : Core.TypeScope) :
    Core.Ty → Option (List (String × List Core.Ty))
  | .named n args => do
    let here := (n,args)
    let some (ps,body) := scope.alias? n | return [here]
    let raw := (s.projected.get[n]?).elim body AliasProjection.next
    let parent := raw.subst (ps.zip args)
    return here :: (← s.chain? scope parent)
  | _ => some []
partial_fixpoint

private def AliasScope.meet? (s : AliasScope) (scope : Core.TypeScope) (f a : Core.Ty) :
    Option (Core.Ty × Core.Ty) := do
  let .named n _ := f | none
  let .named m _ := a | none
  if n == m then return (f,a)
  let link := fun name => s.projected.get.contains name || (scope.alias? name matches some (_, .var _))
  guard (!s.erasing.get.isEmpty && (link n || link m))
  let named := Std.HashMap.ofList (← s.chain? scope a).reverse
  for (name,fs) in ← s.chain? scope f do
    if let some xs := named[name]? then return (.named name fs, .named name xs)
  none

/-- Keep each matched application intact. Open only corresponding
    subterms, preserving the container modes for slot matching. -/
private def AliasScope.align? (s : AliasScope) (scope : Core.TypeScope) :
    Core.Ty → Core.Ty → Option (Core.Ty × Core.Ty) := pair
where
  pair (f a : Core.Ty) : Option (Core.Ty × Core.Ty) := do
    if f matches .var _ then return (f,a)
    let (f,a) := (s.meet? scope f a).getD <| Id.run do
      let target := s.outer scope f
      if target matches .var _ then return (target,a)
      return (target, if target matches .ref _ then s.asLoan scope a else s.outer scope a)
    if let (.named n fs,Core.Ty.named m xs) := (f,a) then
      if n != m then return (f,a)
      let (fs,xs) ← arguments fs xs
      return (.named n fs,.named m xs)
    if (f matches .view .. | .slice _) && (a matches .ref _) then
      let (f,x) ← pair f a.referent
      return (f,.ref x)
    let some inner := f.inner? | return (f,a)
    let some elem := a.inner? | return (f,a)
    let (inner,elem) ← pair inner elem
    return (f.withInner inner,a.withInner elem)
  partial_fixpoint
  arguments (fs xs : List Core.Ty) : Option (List Core.Ty × List Core.Ty) := do
    let f :: more := fs | return (fs,xs)
    let a :: rest := xs | return (fs,xs)
    let (f,a) ← pair f a
    let (fs,xs) ← arguments more rest
    return (f::fs,a::xs)
  partial_fixpoint

/-- Match corresponding constructors before expanding storage. -/
def AliasScope.inputs? (s : AliasScope) (scope : Core.TypeScope) (storage formal actual : Core.Ty) :
    Option (Core.Ty × Core.Ty) := do
  guard (AliasScope.projects storage || !s.erasing.get.isEmpty)
  s.align? scope formal actual

end Vive.Surface.Frame
