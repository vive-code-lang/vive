-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Instantiation.Selection
import Vive.Core.IR.TypeTraversal
import Vive.Core.TypeBindings
import Vive.Core.TypeGrowth.Variables

/-! A method left open by admission can reach a parameterized implementation
    only if its receiver and associated arguments agree simultaneously. -/
namespace Vive.Compiler.Package.Promises.Families
open Core

private abbrev Terms := Std.HashMap String Ty

private def resolve (terms : Terms) (t : Ty) : Ty := Id.run do
  let mut out := t
  repeat
    let .var name := out | break
    let some next := terms[name]? | break
    out := next
  return out

private def children (terms : Terms) : Ty → List Ty
  | .var n => terms[n]?.toList
  | .named _ args => args
  | t => t.inner?.toList

/-- Follow sharing in both incoming types and the current equations.
    In particular, a new assignment must not close a cycle. -/
def mentions (names : List Ty) (t : Ty) (terms : Terms := {}) : Bool := Id.run do
  let mut pending := [t]
  let mut seen : Std.HashSet Ty := {}
  repeat
    let arg :: rest := pending | break
    pending := rest
    if seen.contains arg then continue
    if names.contains arg then return true
    seen := seen.insert arg
    pending := children terms arg ++ pending
  return false

/-- Compare the terms as written. Eager substitution can expand repeated
    parameters exponentially. An exact override must already follow from
    the equations, without assigning any remaining caller parameters. -/
private def solve (left right : List Ty) (known : Terms := {}) (assign := true) : Option Terms := do
  guard (left.length == right.length)
  let mut terms := known
  let mut pending := left.zip right
  let mut seen : Std.HashSet (Ty × Ty) := {}
  repeat
    let (l,r) :: rest := pending | break
    pending := rest
    let a := resolve terms l
    let b := resolve terms r
    if a == b || seen.contains (a,b) then continue
    seen := seen.insert (a,b)
    match a,b with
    | .var n,t | t,.var n =>
      guard (assign && !mentions [.var n] t terms)
      terms := terms.insert n t
    | .named m xs,.named n ys =>
      guard (m == n && xs.length == ys.length)
      pending := xs.zip ys ++ pending
    | _,_ =>
      let x ← a.inner?
      let y ← b.inner?
      guard (a.withInner y == b)
      pending := (x,y) :: pending
  return terms

private def overridden (methods : MethodLookup) (terms : Terms) (app : ProcInstance) :=
  (methods.lookup app.name).any fun row => row.targets.any fun (ts,_) =>
    (solve app.types ts terms false).isSome

/-- Resolve equations inside constructors, not just chains of aliases.
    Cache each subterm once and reuse its value at every occurrence. The
    resulting graph is for dispatch only, never for printing a contract. -/
private def project (terms : Terms) (roots : List Ty) (scopeLocals := false) :
    Std.HashMap Ty Ty := Id.run do
  let mut pending := roots
  let mut next := 0
  let mut known : Std.HashMap Ty Ty := {}
  let mut nodes : Std.HashMap Ty Ty := {}
  repeat
    let t :: rest := pending | break
    if known.contains t then
      pending := rest
      continue
    let args := children terms t
    let missing := args.filter (!known.contains ·)
    unless missing.isEmpty do
      pending := missing ++ pending
      continue
    let fields := args.map (fun arg => known[arg]!)
    let mut value := match t,fields with
      | .var _,[a] => a
      | .named name _,_ => Ty.named name fields
      | _,[a] => t.withInner a
      | _,_ => t
    -- Assign one local name per unsolved variable, not per position.
    -- Two hidden fields can agree, or one can contain the other. Keep
    -- them distinct from the next selection's #family and #open names.
    if scopeLocals && fields.isEmpty then
      if let .var n := t then
        if n.startsWith "#" then
          value := .var s!"#local{next}"
          next := next + 1
    -- Distinct inputs may resolve to identical repeated-child graphs.
    -- Intern children before parents, so grouping the roots compares
    -- the same children rather than unfolding both trees.
    if let some node := nodes[value]? then
      known := known.insert t node
    else
      nodes := nodes.insert value value
      known := known.insert t value
    pending := rest
  return known

private def assignments (pairs : List (Ty × Ty)) : Option Terms :=
  solve (pairs.map Prod.fst) (pairs.map Prod.snd)

/-- Keep a triangular system, not an expanded type per variable.
    Dependencies come after their uses, so a right fold can normalize
    each written right-hand side once and share the resulting graph. -/
def basis? (pairs : List (Ty × Ty)) : Option TypeBindings.Env := do
  if pairs.isEmpty then return []
  let terms ← assignments pairs
  let mut pending := terms.toList.map fun (n,_) => Ty.var n
  let mut seen : Std.HashSet Ty := {}
  let mut basis := []
  repeat
    let t :: rest := pending | break
    if seen.contains t then
      pending := rest
      continue
    let missing := (children terms t).filter (!seen.contains ·)
    unless missing.isEmpty do
      pending := missing ++ pending
      continue
    if let .var n := t then
      if let some value := terms[n]? then basis := (n,value) :: basis
    seen := seen.insert t
    pending := rest
  return basis

structure Arguments where
  entry : List (Option Ty)
  refined : List (Option Ty)
  equations : List (Ty × Ty)
  /-- Caller names in the scoped dispatch graph. Unlike equations,
      these images can involve private fields. Never serialize them. -/
  images : TypeBindings.Env
  deriving DecidableEq, Hashable

/-- Charge every occurrence in a written type, but walk a shared node
    only once. A recursive substitution is not fresh source text. -/
private def sizes (roots : List Ty) : Std.HashMap Ty Nat := Id.run do
  let mut pending := roots
  let mut counts : Std.HashMap Ty Nat := {}
  repeat
    let t :: rest := pending | break
    if counts.contains t then
      pending := rest
      continue
    let args := children {} t
    let missing := args.filter (!counts.contains ·)
    unless missing.isEmpty do
      pending := missing ++ pending
      continue
    counts := counts.insert t (args.foldl (fun n a => n + counts[a]!) 1)
    pending := rest
  return counts

/-- Bound the size of the next separately propagated entry, not just
    the number of visits. Keep the full dispatch graph out of this
    accounting: only the entry and its visible equations are written. -/
def Arguments.bounded (args : Arguments) : Arguments × Bool := Id.run do
  let roots := args.entry.filterMap id ++ args.equations.flatMap fun (a,b) => [a,b]
  let counts := sizes roots
  let fits := fun t => decide (counts[t]! ≤ 1024)
  if roots.all fits then return (args,true)
  -- Even the first visit may arrive through many forwarding workers.
  -- Keep the exact selection and independent small operands intact.
  let entry := args.entry.map fun field => field.filter fits
  let equations := args.equations.filter fun (x,y) => fits x && fits y
  return ({args with entry,equations},false)

/-- Intersect the two solved graphs, preferring an existing spelling
    at every node. If X=B[2] and Y=E[2] with B and E both supplied
    by C, the common spelling C[2] need not occur on either route.
    Track the size before serializing: never turn shared evidence
    into a larger tree than the written terms being combined. -/
private def commonTerm (first : Std.HashMap (Ty × Ty) Ty) (counts : Std.HashMap Ty Nat) (budget : Nat)
    (lhs rhs : Ty) (requireShape := false) : Option Ty := do
  let mut pending := [(lhs,rhs)]
  let mut known : Std.HashMap (Ty × Ty) (Ty × Nat) := {}
  repeat
    let (x,y) :: rest := pending | break
    if known.contains (x,y) then
      pending := rest
      continue
    -- The root stays at the bottom of the worklist. When establishing
    -- a variable's equation, use its name only below the root.
    let written := if requireShape && rest.isEmpty then none else first[(x,y)]?
    if let some t := written then
      known := known.insert (x,y) (t,counts[t]!)
    else
      let args ← match x,y with
        | .named n xs,.named m ys => do
          guard (n == m && xs.length == ys.length)
          pure (xs.zip ys)
        | _,_ => do
          guard (x.withInner .word == y.withInner .word)
          pure (x.inner?.toList.zip y.inner?.toList)
      let missing := args.filter (!known.contains ·)
      unless missing.isEmpty do
        pending := missing ++ pending
        continue
      let size := args.foldl (fun n pair => n + known[pair]!.2) 1
      guard (size <= budget)
      let fields := args.map fun pair => known[pair]!.1
      let t := match x,fields with
        | .named n _,_ => Ty.named n fields
        | _,[child] => x.withInner child
        | _,_ => x
      known := known.insert (x,y) (t,size)
    pending := rest
  return known[(lhs,rhs)]!.1

/-- Two separate projections have separate intern tables. Compare the
    paired nodes once, not once per path from a refined argument. -/
private def sameGraph (a b : Ty) : Bool := Id.run do
  if a.hashCode != b.hashCode then return false
  let mut pending := [(a,b)]
  let mut seen : Std.HashSet (Ty × Ty) := {}
  repeat
    let pair@(x,y) :: rest := pending | break
    pending := rest
    if seen.contains pair then continue
    seen := seen.insert pair
    match x,y with
    | .named n xs,.named m ys =>
      unless n == m && xs.length == ys.length do return false
      pending := xs.zip ys ++ pending
    | _,_ =>
      unless x.withInner .word == y.withInner .word do return false
      if let some t := x.inner? then pending := (t,y.inner?.get!) :: pending
  return true

private def sameImages (a b : TypeBindings.Env) :=
  a.isEqv b fun (n,x) (m,y) => n == m && sameGraph x y

instance : BEq Arguments where
  beq a b := a.entry == b.entry && a.equations == b.equations && sameImages a.images b.images &&
    a.refined.isEqv b.refined fun x y => match x,y with
      | some s,some t => sameGraph s t
      | none,none => true
      | _,_ => false

private structure Evidence where
  equations : List (Ty × Ty)
  names : List String
  term : Ty → Ty → Option Ty

/-- Index visible names by their solved images. At a single selection
    the two images coincide. A private variable cannot be an operand,
    but its value may be a constructor over visible caller arguments. -/
private def evidence (roots : List Ty) (l r : Std.HashMap Ty Ty) (hidden : List Ty := []) :
    Evidence := Id.run do
  -- A class has names and can also have a shape. Intersect both,
  -- even when every route calls the argument A. A=B[2], B=C and
  -- A=F[2], F=C share A=C[2] without sharing either written equation.
  let counts := sizes roots
  let names := counts.fold (fun ns t _ => match t with
    | .var n => if n.startsWith "#" || hidden.contains t then ns else n :: ns
    | _ => ns) []
  let names := names.mergeSort
  let mut first : Std.HashMap (Ty × Ty) Ty := {}
  let mut shapes := []
  let mut pairs := []
  for name in names do
    let t := Ty.var name
    let value := (l[t]!,r[t]!)
    if let some p := first[value]? then
      pairs := (p,t) :: pairs
    else
      first := first.insert value t
      unless (value.1 matches .var _) || (value.2 matches .var _) do
        shapes := (t,value) :: shapes
  let visible := fun (t : Ty) => !t.anyTerm fun
    | .var n => n.startsWith "#"
    | _ => false
  for t in roots do
    if visible t then first := first.insertIfNew (l[t]!,r[t]!) t
  let budget := Thunk.mk fun _ => roots.foldl (fun n t => n + counts[t]!) 0
  let build := fun x y shape => (commonTerm first counts budget.get x y shape).filter visible
  for (t,x,y) in shapes do
    if let some shape := build x y true then pairs := (t,shape) :: pairs
  return ⟨pairs.reverse,names,fun x y => build l[x]! r[y]! false⟩

/-- Each written term has two images, one on each incoming route.
    Equal image pairs give the common equations. For an argument
    supplied as X on the left and Y on the right, look up (L X, R Y)
    before discarding route-specific facts: X=B on one route and Y=B
    on the other still establish B, even if neither equation is shared. -/
def Arguments.common (a b : Arguments) : Arguments := Id.run do
  let same := fun (x y : Option Ty) => if x == y then x else none
  let refined := a.refined.zipWith (fun x y => do
    let t ← x
    guard (sameGraph t (← y))
    return t) b.refined
  let images := a.images.filter fun (n,t) => (b.images.lookup n).any (sameGraph t)
  let direct := Arguments.mk (a.entry.zipWith same b.entry) refined [] images
  if a.equations.isEmpty && b.equations.isEmpty then return direct
  if a.equations == b.equations && a.entry == b.entry then return {a with refined,images}
  let some left := assignments a.equations | return direct
  let some right := assignments b.equations | return direct
  let roots := a.equations.flatMap (fun (x,y) => [x,y]) ++ a.entry.filterMap id ++
    b.entry.filterMap id ++ b.equations.flatMap (fun (x,y) => [x,y])
  let r := project right roots
  let facts := evidence roots (project left roots) r
  let entry := a.entry.zipWith (fun x y => do
    let lhs ← x
    let rhs ← y
    if lhs == rhs || r[lhs]! == r[rhs]! then return lhs
    facts.term lhs rhs) b.entry
  return ⟨entry,refined,facts.equations,images⟩

/-- A whole expression can be public even when one of its fields
    is not. Relate only subterms of the actual duty to caller names;
    never assign the name of an array to its element. -/
def Arguments.whole (route : Arguments) (locals roots : List Ty) : List (Ty × Ty) := Id.run do
  if route.images.isEmpty || !roots.any (fun t => !(children {} t).isEmpty) then return []
  let mut terms : Terms := {}
  for localTy in locals, value in route.refined do
    let .var n := localTy | continue
    let some image := value | continue
    terms := terms.insert n image
  if terms.isEmpty then return []
  -- Compare interned images, not the fully expanded operands. Include
  -- every public spelling: distinct callers can pin different aliases.
  let known := project terms (roots ++ route.images.map Prod.snd)
  let mut names : Std.HashMap Ty (List Ty) := {}
  for (name,t) in route.images do
    let image := known[t]!
    names := names.insert image (.var name :: names.getD image [])
  let mut pending := roots
  let mut seen : Std.HashSet Ty := {}
  let mut pairs := []
  repeat
    let t :: rest := pending | break
    pending := rest
    if seen.contains t then continue
    seen := seen.insert t
    let args := children {} t
    if args.isEmpty then continue
    pending := args ++ pending
    let some found := names[known[t]!]? | continue
    if mentions locals t then
      for name in found do pairs := (t,name) :: pairs
  return pairs.reverse

/-- Exhibit each equality at a single occurrence. For example, under
    Box<A> with A=B[2] and B=C, show Box<B[2]> and Box<C[2]>. The
    checker recovers both equations from these witnesses. Descend
    through the written children of each spelling once; a shared
    subgraph needs neither a witness per path nor a Cartesian product. -/
private def spellings (known : Std.HashMap Ty Ty) (groups : Std.HashMap Ty (List Ty)) (t : Ty) :
    List Ty := Id.run do
  let mut result := [t]
  let mut seen : Std.HashSet Ty := {}
  let mut pending : List (Ty × List (Ty × Nat)) := [(t,[])]
  repeat
    let (sub,path) :: rest := pending | break
    pending := rest
    if seen.contains sub then continue
    let group := groups.getD known[sub]! []
    for other in sub :: group do
      if seen.contains other then continue
      seen := seen.insert other
      if sub != other then
        let witness := path.foldl (fun child (parent,i) => match parent with
          | .named n args => Ty.named n (args.set i child)
          | _ => parent.withInner child) other
        result := witness :: result
      let args := children {} other
      for child in args, i in [:args.length] do
        pending := (child,(other,i) :: path) :: pending
  return result

/-- A pin outlives the call that established it. Publish the caller's
    equivalent spellings with each operand rather than omitting an
    obligation only while the direct call is still present. -/
def alternatives (equations : List (Ty × Ty)) (args : List (Option Ty)) : Ty → List Ty := Id.run do
  if equations.isEmpty then return fun t => [t]
  let some terms := assignments equations | return fun t => [t]
  let written := equations.flatMap fun (a,b) => [a,b]
  let operands := args.filterMap id
  let known := project terms (operands ++ written)
  let mut groups : Std.HashMap Ty (List Ty) := {}
  for t in written do
    let key := known[t]!
    let group := groups.getD key []
    unless group.contains t do groups := groups.insert key (t :: group)
  let index := Std.HashMap.ofList (operands.map fun t => (t,Thunk.mk fun _ => spellings known groups t))
  return fun t => (index[t]?.map (·.get)).get!

/-- Record a caller expression where a parameter occurs in the written
    receiver or associated arguments. A later equation such as A = word
    can fix dispatch, but cannot replace that expression in a contract. -/
private def origins (pattern actual hidden : List Ty) : TypeBindings.Env :=
  let record := fun (env : TypeBindings.Env) n t =>
    if !hidden.isEmpty && mentions hidden t then env else
    match env.lookup n with
    | none => (n,t) :: env
    | some prev =>
      if TypeGrowth.isGround prev && !TypeGrowth.isGround t then (n,t) :: env else env
  (pattern.zip actual).foldl (fun env (p,t) => TypeBindings.gather (m := Id) record env p t) []

/-- The selected tuple may contain large shared substitutions. Use it
    for dispatch and unification, never as written evidence. Positions
    private to the enclosing worker can connect two public terms, but
    cannot themselves stand for a caller's argument. -/
private def matched? (methods : MethodLookup) (target : String) (params pattern types source hidden : List Ty)
    (guards : List ProcInstance) (prior : TypeBindings.Env) : Option Arguments := do
  -- Both the selected arguments and these images use the preceding
  -- projection's local names. Solve them before scoping the next graph.
  let known := prior.filter fun (n,t) => t != .var n
  let terms ← solve pattern types (.ofList known)
  guard (!overridden methods terms ⟨target,params⟩ && !guards.any (overridden methods terms))
  let terms ← if source == types then some terms else solve pattern source terms
  let written := origins pattern source hidden
  -- A fixed associated type can occur only in the implementation.
  -- Instantiate the pattern once with written origins, not with the
  -- expanded solution. Keep its visible subterms even in an open family.
  let operands := source ++ TypeBindings.substTuple pattern written ++ prior.map (Ty.var ·.1)
  let known := project terms (params ++ operands) (scopeLocals := true)
  let facts := evidence operands known known (params ++ hidden)
  -- A=K[2] may not yet have a public spelling for K. Retain A's
  -- image so the next selection can recover the entire operand, or
  -- derive A=Gate[2] once K is fixed. Only names enter evidence.
  -- Keep even unchanged field names. For B=Box<A,C> the next call
  -- may mention only B, then refine A to word. A must participate in
  -- the new equations regardless of which spelling introduced B.
  let images := facts.names.map fun n => (n,known[Ty.var n]!)
  let entry := params.map fun param => do
    let .var n := param | none
    if let some t := written.lookup n then return t
    facts.term param param
  return ⟨entry,params.map (fun p => some known[p]!),facts.equations,images⟩

private def parameters (count : Nat) :=
  (List.range count).map fun i => Ty.var s!"#family{i}"

/-- An ordinary helper can receive an expression such as U[2] as
    one parameter. Recover its caller spelling before changing scope,
    just as for a registered worker, without consuming a receiver. -/
def direct? (methods : MethodLookup) (call : ProcInstance) (source hidden : List Ty)
    (prior : TypeBindings.Env) : Option Arguments :=
  let params := parameters call.types.length
  matched? methods call.name params params call.types source hidden [] prior

def arguments? (methods : MethodLookup) (name : String) (f : InterfaceImpl) (types : List Ty)
    (guards : List ProcInstance) (source : List Ty := types) (hidden : List Ty := [])
    (prior : TypeBindings.Env := []) :=
  let params := parameters f.params.length
  let pattern := .named name params :: f.types params
  matched? methods f.target params pattern types source hidden guards prior

/-- A fixed receiver consumes the first argument. The remaining arguments
    are the worker's parameters, including any occurrence of the receiver
    hidden inside an argument of the calling worker. -/
def receiver? (methods : MethodLookup) (key : Ty) (target : String) (types source hidden : List Ty)
    (guards : List ProcInstance) (prior : TypeBindings.Env) :=
  let params := parameters types.tail.length
  matched? methods target params (key :: params) types source hidden guards prior

end Vive.Compiler.Package.Promises.Families
