-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Ownership.Model
import Vive.Surface.Provider.Prepare

namespace Vive.Surface.Profiles.ScopedPatterns

private structure Pattern where
  tag : Token
  rhs : Expr
  firstCall : Nat
  afterRhs : Nat
  deriving Inhabited

private structure Scan where
  calls : Array Token := #[]
  patterns : Array Pattern := #[]
  markers : Array (Site × Nat) := #[]
  hasLoop : Bool := false
  deriving Inhabited

mutual
  private partial def expression (a : Scan) : Expr → Scan
    | .call n args => args.foldl expression {a with calls := a.calls.push n}
    | .binary _ x y | .index x _ y => expression (expression a x) y
    | .unary _ x | .field x _ | .propagate _ x | .awaitTask _ x => expression a x
    | .window x _ lo hi => expression (expression (expression a x) lo) hi
    | .matchValue _ value arms => arms.foldl (fun s (_,_,_,e) => expression s e) (expression a value)
    | .spawn _ body => body.foldl statement a
    | .literal .. | .boolean .. | .name _ => a
  private partial def statement (a : Scan) (s : Stmt) : Scan :=
    match s with
    | .usingOwner _ _ e =>
      let b := expression a e
      {b with markers := b.markers.push (s.site,b.calls.size)}
    | .patternBind tag _ rhs no =>
      let b := expression a rhs
      no.foldl statement {b with patterns := b.patterns.push ⟨tag,rhs,a.calls.size,b.calls.size⟩}
    | .bind _ _ e | .assign _ e | .assignField _ _ e | .unpack _ _ e |
      .capture _ e => expression a e
    | .store _ i e => expression (expression a i) e
    | .ret _ e => e.elim a (expression a)
    | .branch e y n => n.foldl statement (y.foldl statement (expression a e))
    | .loop e body | .count _ e body =>
      body.foldl statement (expression {a with hasLoop := true} e)
    | .taskScope _ body => body.foldl statement a
    | .matchValue _ e arms => arms.foldl (fun b arm => arm.2.2.foldl statement b) (expression a e)
    | .transfer _ => a
end

/-- An explicit Core target remains explicit when reached through a private helper. -/
private def explicitTargets (checked : CheckedModule) : Std.HashSet String := Id.run do
  let mut callers : Std.HashMap String (Array String) := {}
  let mut work := #[]
  for f in checked.functions do
    let name := f.decl.name.text
    for callee in f.calls do
      callers := callers.alter callee fun xs => some ((xs.getD #[]).push name)
    if f.decl.value matches .function {body := .provider .., ..} then work := work.push name
  let mut seen := Std.HashSet.ofList work.toList
  while !work.isEmpty do
    let name := work.back!
    work := work.pop
    for caller in callers.getD name #[] do
      unless seen.contains caller do
        seen := seen.insert caller
        work := work.push caller
  return seen

private def mixed (parsed : ParsedModule) (fn : CheckedFunction) (body : Array Stmt)
    (a : Scan) (env : TypeEnv) (root : String) (explicit taking : Std.HashSet String) :
    Except String Unit := do
  let p := a.patterns[0]!
  let refuse := fun (s : Site) (message : String) => failAt (α := Unit) fn.path s "S_SCOPE" message
  if parsed.name.text != root then refuse p.tag.toSite "imported mixed functions require a separate profile"
  if let some other := a.patterns[1]? then refuse other.tag.toSite "mixed functions admit one scalar pattern"
  if let some (s,_) := a.markers[1]? then
    refuse ((parsed.statementHeads[s.key]?.map (·.toSite)).getD s) "mixed functions admit one using marker"
  let (marker,afterAcquisition) := a.markers[0]!
  let some i := body.findIdx? (·.site.key == marker.key)
    | return ← refuse p.tag.toSite "mixed patterns require the immediate function block"
  let some j := body.findIdx? (·.site.key == p.tag.toSite.key)
    | return ← refuse p.tag.toSite "mixed patterns require the immediate function block"
  if j < i then refuse p.tag.toSite "mixed patterns must follow their using marker"
  if a.hasLoop then refuse p.tag.toSite "mixed patterns do not yet admit loops"
  let .result ok err := (fn.info p.rhs).type
    | return ← refuse p.tag.toSite "mixed patterns require scalar Result outcomes"
  unless env.isScalar ok && env.isScalar err do refuse p.tag.toSite "mixed patterns require scalar Result outcomes"
  if let some call := a.calls.find? (explicit.contains ·.text) then
    refuse call.toSite "mixed patterns do not yet admit explicit Core targets or instances"
  if let some call := (a.calls.extract afterAcquisition p.firstCall).find? (taking.contains ·.text) then
    refuse call.toSite "mixed pattern prefix cannot explicitly consume an owner"
  if let some call := (a.calls.extract p.firstCall p.afterRhs).find? (taking.contains ·.text) then
    refuse call.toSite "mixed pattern RHS requires a retained owner call"

/-- Use the linked function bodies, their checked expression types and the actual physical provider
    plans. A stored provider sum or an owning alternative cannot use the copyable-pattern profile. -/
def check (units : Array (String × ParsedModule)) (checked : CheckedModule) (root : String)
    (providers : Provider.Plans) : Except String Unit := do
  let functions := checked.functions.filter (·.hasPattern)
  if functions.isEmpty then return
  let modules := Std.HashMap.ofList units.toList
  let ownership := Ownership.Model.infer checked.types
  let mut stored : Std.HashSet Ty := {}
  let mut taking : Std.HashSet String := {}
  for (name,plan) in providers do
    let some signature := checked.types.signatures[name]? | continue
    if plan.stored.isSome then stored := stored.insert signature.result
    if signature.modes.contains .take then taking := taking.insert name
  let targets := explicitTargets checked
  for f in functions do
    let .function {body := .statements body, ..} := f.decl.value | continue
    let a := body.foldl statement {}
    for p in a.patterns do
      let ty := (f.info p.rhs).type
      if ownership.linear ty then
        failAt f.path p.tag.toSite "S_RESOURCE" "scalar pattern bindings cannot discard resource alternatives"
      if stored.contains ty then
        failAt f.path p.tag.toSite "S_UNSUPPORTED" "scalar pattern bindings do not yet admit variant-backed outcomes"
    unless a.markers.isEmpty do
      mixed (modules.get! f.path) f body a checked.types root targets taking

end Vive.Surface.Profiles.ScopedPatterns
