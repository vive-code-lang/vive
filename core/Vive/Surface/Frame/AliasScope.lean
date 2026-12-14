-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.IR.TypeTraversal

/-! The checked storage and the written arguments of transparent aliases. -/
namespace Vive.Surface.Frame

/-- Keep the next alias target for matching. Share the opened
    aggregate for field and element projections. -/
structure AliasProjection where
  next : Core.Ty
  body : Core.Ty
  applied : Bool

private abbrev Projections := Std.HashMap String AliasProjection

def AliasScope.projects (ty : Core.Ty) : Bool :=
  ty matches .array .. | .view .. | .slice .. | .ref .. | .buf .. | .cell .. | .slots .. | .named _ (_ :: _)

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
    let raw ← (({} : Core.TypeScope).resolveExpr bindings rhs).toOption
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
    return (t,cache.insert name ⟨next,t,applied⟩)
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
  erasing : Thunk (Std.HashSet String) := Thunk.mk fun _ => resolved.get.toOption.elim {} fun scope =>
    scope.foldAliases (fun ns name (ps,ty) =>
      if ps.any (fun p => !ty.anyTerm (· == .var p)) then ns.insert name else ns) {}
  erasesFloat : Thunk Bool := Thunk.mk fun _ =>
    resolved.get.toOption.any fun scope => erasing.get.any fun name =>
      scope.alias? name matches some (_, .fp _) | some (_, .var _)

abbrev AliasScope.get (s : AliasScope) := s.resolved.get

def AliasScope.hasArguments (s : Option AliasScope) (ty : String) :=
  ty.back == '>' || s.any fun scope => (scope.projected.get[ty]?).any (·.applied)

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
    | some (ps,_) => (s.projected.get[n]?).elim t (·.body.subst (ps.zip args))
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

/-- Rebuild a unary type after matching its child. -/
private def withInner (ty value : Core.Ty) : Core.Ty :=
  match ty with
  | .array n _ => .array n value
  | .arrayPrefix n _ => .arrayPrefix n value
  | .view w _ => .view w value
  | .slice _ => .slice value
  | .ref _ => .ref value
  | .buf _ => .buf value
  | .cell _ => .cell value
  | .slots _ => .slots value
  | .compact _ => .compact value
  | .destination _ => .destination value
  | .destinations _ => .destinations value
  | _ => ty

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
      let value := s.outer scope a
      let value : Core.Ty := if (target matches .ref _) && !(value matches .ref _) then .ref value else value
      return (target,value)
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
    return (withInner f inner,withInner a elem)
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
