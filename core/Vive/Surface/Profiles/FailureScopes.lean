-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Profiles.Counts
import Lean.Data.Json

namespace Vive.Surface.Profiles.FailureScopes

structure Profile where
  markedOwners : Nat := 0
  usesCount : Bool := false
  loopScope : Bool := false
  moduleScope : Bool := false
  experimental : Bool := false
  publicAdmission : Bool := false
  terminalSharing : Bool := false
  singleCountOwner : Bool := false
  mixedFunctions : Std.HashSet (String × String) := {}
  deriving Inhabited

def Profile.marked (p : Profile) := p.markedOwners != 0

private structure Body where
  markers : Array (Token × Site) := #[]
  loopSite : Option Site := none
  nestedMarker : Option (Site × Site) := none
  nestedPropagation : Option Site := none
  count : Bool := false
  pattern_ : Bool := false
  unmarkedAcquire : Bool := false
  deriving Inhabited

private def headSite (u : ParsedModule) (s : Stmt) : Site :=
  (u.statementHeads[(s.site.line,s.site.column)]?).map (·.toSite) |>.getD s.site

private partial def visitExpr (acquires : Std.HashSet String) (b : Body) (e : Expr)
    (whole := false) (marked := false) : Body := Id.run do
  let child := fun a x => visitExpr acquires a x
  match e with
  | .call n args =>
    return args.foldl child {b with unmarkedAcquire := b.unmarkedAcquire || (!marked && acquires.contains n.text)}
  | .propagate n x =>
    return child (if whole then b else {b with nestedPropagation := b.nestedPropagation <|> some n.toSite}) x
  | .binary _ a c | .index a _ c => return child (child b a) c
  | .window a _ c d => return child (child (child b a) c) d
  | .matchValue _ value arms => return arms.foldl (fun a (_,_,_,e) => child a e) (child b value)
  | .unary _ x | .field x _ | .awaitTask _ x => return child b x
  | _ => return b

private partial def scan (u : ParsedModule) (acquires : Std.HashSet String) (loopSite : Option Site)
    (b : Body) (s : Stmt) : Body := Id.run do
  let expr := visitExpr acquires
  let inside := scan u acquires loopSite
  let head := headSite u s
  match s with
  | .usingOwner p _ e =>
    let nested := b.nestedMarker <|> loopSite.map (fun l => (l,head))
    return visitExpr acquires {b with markers := b.markers.push (p,head), nestedMarker := nested} e false true
  | .loop e body | .count _ e body =>
    let facts := expr {b with loopSite := b.loopSite <|> some head, count := b.count || (s matches .count ..)} e
    return body.foldl (scan u acquires (loopSite <|> some head)) facts
  | .branch c yes no => return no.foldl inside (yes.foldl inside (expr b c))
  | .patternBind _ _ e failed => return failed.foldl inside (expr {b with pattern_ := true} e)
  | .matchValue _ e arms => return arms.foldl (fun a arm => arm.2.2.foldl inside a) (expr b e)
  | .bind _ _ e | .assign _ e | .assignField _ _ e => return visitExpr acquires b e true
  | .unpack _ _ e | .capture _ e => return expr b e
  | .store _ i e => return expr (expr b i) e
  | .ret _ e => return e.elim b (fun x => expr b x)
  | .taskScope _ body => return body.foldl inside b
  | .transfer _ => return b

private def rawAcquires (u : ModuleFacts) : Std.HashSet String := Id.run do
  let resources := Std.HashSet.ofList (u.resources.toList.map (·.1.name.text))
  let mut names := {}
  for f in u.functions do
    if let some (.result ok _) := f.fn.result then
      if resources.contains ok.text then names := names.insert f.decl.name.text
  return names

private def flag (features : Lean.Json) (name : String) :=
  (features.getObjValAs? Bool name).toOption.getD false

/-- Select marked ownership profiles using the whole authored closure, including
    private functions outside the public call graph. Counts and nested propagation
    apply to the same statement operands in every entry path. -/
def admitGraph (g : Graph) (profile : Option String) (features : Lean.Json) :
    Except String Profile := do
  let single := flag features "experimental_failure_scopes"
  let moduleProbe := flag features "experimental_module_failure_scopes"
  let loops := flag features "experimental_loops"
  let sharing := flag features "terminal_sharing"
  if sharing && !loops then
    let u := g.units[0]!
    u.fail u.source.name.toSite "S_SCOPE" "terminal sharing requires the standalone internal loop probe"
  unless (g.site? (·.facts.scopedOwner)).isSome do return {}
  if (g.site? (·.facts.count)).isSome then
    if profile == some "control" then
      let (u,s) := (g.site? (·.facts.count)).get!
      u.fail s "S_UNSUPPORTED" "count iteration requires the normal checked Source profile"
    counts g
  let mut functions := #[]
  let mut first : Option (ModuleFacts × Site) := none
  let mut markedOwners := 0
  let mut countedStack := false
  let mut onlyMarked := true
  let mut usesCount := false
  for u in g.units do
    let acquire := rawAcquires u
    for f in u.functions do
      let .statements body := f.fn.body | continue
      let b := body.foldl (scan u.source acquire none) {}
      usesCount := usesCount || b.count
      onlyMarked := onlyMarked && !b.unmarkedAcquire
      let some (_,site) := b.markers[0]? | continue
      first := first <|> some (u,site)
      markedOwners := markedOwners + b.markers.size
      countedStack := countedStack || (b.count && b.markers.size ≥ 2)
      functions := functions.push (u,f,b)
  let some (firstUnit,firstSite) := first | return {}
  let modular := g.units.size != 1 || !g.units[0]!.source.imports.isEmpty
  let markedLoop := functions.findSome? fun (u,_,b) => b.loopSite.map (u,·)
  if g.units.any (fun u => u.resources.any (·.1.isPublic)) then
    if loops then
      let some (u,s) := g.units.findSome? (fun u => (u.resources.find? (·.1.isPublic)).map (fun r => (u,r.1.name.toSite))) | return {}
      u.fail s "S_SCOPE" "loop failure scopes require private resources"
    firstUnit.fail firstSite "S_SCOPE" "failure scopes require private resource bindings throughout the module graph"
  if g.units.any (·.operations) then firstUnit.fail firstSite "S_SCOPE" "failure scopes cannot mix with private operation units"
  if let some (u,s) := markedLoop then
    if modular then u.fail s "S_SCOPE" "marked loops currently require a standalone private resource module"
  let normalLoops := markedLoop.isSome && !single && !moduleProbe && !loops
  let wide := usesCount && onlyMarked && countedStack
  for (u,f,b) in functions do
    let (firstPolicy,site) := b.markers[0]!
    unless f.fn.result.any (· matches .result ..) do u.fail site "S_SCOPE" "failure scopes require an enclosing Result contract"
    if b.markers.any (fun row => row.1.text != firstPolicy.text) then
      u.fail site "S_SCOPE" "mixed failure policies require a separate profile"
    if f.fn.params.any (fun p => p.type.any fun t => match t with
      | .named n => u.resources.any (·.1.name.text == n.text) | _ => false) then
      u.fail f.decl.name.toSite "S_SCOPE" "failure scopes with incoming owners require a separate profile"
    if let some l := b.loopSite then
      if !loops && !normalLoops && !b.pattern_ then u.fail l "S_SCOPE" "loops are outside the failure-scope experiment"
      let limit := if b.count && wide then 4 else 1
      if (loops || normalLoops) && b.markers.size > limit then
        if limit == 1 then u.fail site "S_SCOPE" "loop failure experiment admits one marked acquisition per function"
        else u.fail b.markers[4]!.2 "S_SCOPE" "count failure profile admits at most 4 marked acquisitions per function"
      if let some (outer,marker) := b.nestedMarker then
        u.fail (if usesCount then marker else outer) "S_SCOPE" "marked acquisition inside a loop requires a separate profile"
    if let some s := b.nestedPropagation then u.fail s "S_SCOPE" "failure-scope propagation requires a complete statement operand"
  let experimental := if modular then moduleProbe else single || loops
  return {
    markedOwners, usesCount, loopScope := markedLoop.isSome, moduleScope := modular
    experimental, publicAdmission := !experimental, terminalSharing := normalLoops || sharing
    singleCountOwner := usesCount && !wide
    mixedFunctions := Std.HashSet.ofList (functions.toList.filterMap fun (u,f,b) =>
      if b.pattern_ then some (u.source.name.text,f.decl.name.text) else none)
  }

def admit (units : Array (String × ParsedModule)) (profile : Option String) (features : Lean.Json) :=
  admitGraph (Graph.ofModules units) profile features

end Vive.Surface.Profiles.FailureScopes
