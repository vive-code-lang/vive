-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Resolve.Names
import Vive.Surface.Resident.Syntax
import Vive.Surface.Profiles.Facts
import Vive.Surface.Ownership.Signatures

namespace Vive.Surface.Resolve

structure Authored where
  decl : Decl
  owner : Scope
  deriving Inhabited

abbrev Declarations := Std.HashMap String Authored

private def isResource (ds : Declarations) (name : String) : Bool :=
  ds[name]?.any (·.decl.value matches .resource _)

private def isSum (ds : Declarations) (name : String) : Bool :=
  ds[name]?.any (·.decl.value matches .sum _)

private def isOwnerRef (ds : Declarations) : TypeRef → Bool
  | .named n => isResource ds n.text
  | _ => false

private def isScalarRef (ds : Declarations) : TypeRef → Bool
  | .named n => (n.text == "Bool" && !ds.contains n.text) ||
      ds[n.text]?.any (·.decl.value matches .domain ..)
  | _ => false

private def leaves : TypeRef → Array Token
  | .result a b => #[a,b]
  | .named t => #[t]
  | .host _ => #[]

/-- Admitted named outcomes have direct scalar/resource payloads. Include their
    owners in binding authority; a result name cannot hide another module's duty.
    Nested outcomes are rejected separately, so no recursive expansion is needed. -/
private def ownerLeaves (ds : Declarations) (ty : TypeRef) : Array Token :=
  (leaves ty).flatMap fun ref =>
    if isResource ds ref.text then #[ref]
    else match ds[ref.text]? with
      | some authored => match authored.decl.value with
        | .sum arms => ((arms.flatMap (·.2)).flatMap leaves).filter (isResource ds ·.text)
        | _ => #[]
      | none => #[]

private def publicOwningOutcome (ds : Declarations) (ty : TypeRef) : Bool :=
  (leaves ty).any fun ref => !isResource ds ref.text &&
    ds[ref.text]?.any (·.decl.isPublic) && !(ownerLeaves ds (.named ref)).isEmpty

private def closedLeaf (ds : Declarations) (owner : Scope) (at_ ref : Token) : Except String Unit := do
  if let some d := ds[ref.text]? then
    unless d.decl.isPublic do
      let category := if d.decl.value matches .resource _ then "resource" else "type"
      owner.problem at_ "S_VISIBILITY" s!"public signature exposes private {category} {ref.text}"

private def closed (ds : Declarations) (owner : Scope) (at_ : Token) (ty : TypeRef) : Except String Unit := do
  for ref in leaves ty do closedLeaf ds owner at_ ref

/-- Scheme binders are lexical syntax, not same-spelled global declarations.
    Every fixed auxiliary leaf still requires the ordinary public closure. -/
private def closedParameters (ds : Declarations) (owner : Scope) (at_ : Token)
    (parameters : Array Token) (ty : TypeRef) : Except String Unit := do
  for ref in leaves ty do
    unless parameters.any (·.text == ref.text) do closedLeaf ds owner at_ ref

private def resultTags (ds : Declarations) (r : Option TypeRef) : Array String := Id.run do
  match r with
  | some (.result ..) => return #["Ok","Err"]
  | some (.named t) =>
    if let some a := ds[t.text]? then
      if let .sum tags := a.decl.value then return tags.map (·.1.text)
  | _ => pure ()
  return #[]

def checkResultName (ds : Declarations) (s : Scope) (d : Decl) (f : FunctionDecl) : Except String Unit := do
  let short := (d.name.text.splitOn ".").getLast!
  if (resultTags ds f.result).contains short then
    s.problem d.name "S_DUPLICATE" "function name also names its result alternative"

private def checkFunction (ds : Declarations) (s : Scope) (d : Decl) (f : FunctionDecl) : Except String Unit := do
  if f.body matches .forwarding .. then return
  -- Lexical scheme binders must not acquire ownership or outcome rules from a
  -- same-spelled global declaration. Template admission validates their kind.
  if !f.typeParameters.isEmpty then
    if d.isPublic then
      for p in f.params do
        let some ty := p.type | s.problem p.name "S_SIGNATURE" "public parameters require explicit types"
        closedParameters ds s p.name f.typeParameters ty
      let some result := f.result | s.problem d.name "S_SIGNATURE" "public functions require an explicit result"
      closedParameters ds s d.name f.typeParameters result
    return
  checkResultName ds s d f
  for p in f.params do
    if p.type.any (publicOwningOutcome ds) then
      -- Defer only an explicit Source take to the exact resolved gate.
      -- The declaration shape is not a provider mapping or authority grant.
      unless p.mode == .take && (f.body matches .statements _) &&
          p.type.any (fun ty => ty matches .named _) do
        s.problem p.name "S_UNSUPPORTED" "owning outcome parameters require a separate Source carrier profile"
  if (f.body matches .statements _) && f.result.any (publicOwningOutcome ds) then
    -- Declared names were canonically resolved; token sites are not type identity.
    -- This only defers syntax eligibility to the exact typed mapping/origin gate.
    let sameInput := fun (p : ParamDecl) => p.mode == .take && (match p.type,f.result with
      | some (.named input),some (.named result) => input.text == result.text
      | _,_ => false)
    let formalReturn := f.params.any fun p => sameInput p &&
      (Ownership.Signatures.directInputReturn? f p.name.text).isSome
    let sourceCallReturn := f.params.any fun p => sameInput p &&
      (Ownership.Signatures.directInputCallReturn? f p.name.text).isSome
    unless formalReturn || sourceCallReturn do
      -- No stored-input Source return was deferred. Preserve the separate
      -- ordinary-resource direct provider authority path unchanged.
      let some (target,_) := Ownership.Signatures.directCallReturn? f
        | s.problem d.name "S_UNSUPPORTED" "authored owning outcome returns require a separate Source carrier profile"
      let provided := ds[target.text]?.any fun a => a.decl.isPublic &&
        (a.decl.value matches .function {body := .provider ..,..})
      unless provided do
        s.problem d.name "S_UNSUPPORTED" "owning returns require a direct public provider call"
  let external := f.body matches .provider .. | .signature
  if external then
    let signature := (f.params.filterMap (·.type)) ++ f.result.toArray
    let owners := signature.flatMap (ownerLeaves ds)
    for ref in owners do
      let module := (ds.get! ref.text).owner.unit.parsed.name.text
      if module != s.unit.parsed.name.text then
        s.problem d.name "S_VISIBILITY" s!"only {module} may bind Core operations for {ref.text}"
    if d.isPublic && (owners.isEmpty || !(f.body matches .provider ..)) then
      s.problem d.name "S_LIBRARY" "Core binding prototypes must remain private to their Surface module"
  if d.isPublic then
    for p in f.params do
      let some ty := p.type | s.problem p.name "S_SIGNATURE" "public parameters require explicit types"
      if isOwnerRef ds ty && !(ds.get! ty.spelling).decl.isPublic then
        s.problem p.name "S_UNSUPPORTED" s!"public input exposes private resource {ty.spelling}"
      closedParameters ds s p.name f.typeParameters ty
    let some result := f.result | s.problem d.name "S_SIGNATURE" "public functions require an explicit result"
    closedParameters ds s d.name f.typeParameters result

/-- Every public type exposed by a signature is resolved in its declaring unit.
    Resource providers additionally belong to the module defining the resource. -/
def checkContract (ds : Declarations) (s : Scope) (d : Decl) : Except String Unit := do
  match d.value with
  | .resource none =>
    -- Match the actual authored declaration, before names were qualified.
    -- This only defers a candidate to the checked provider/ownership pipeline.
    let original := s.unit.parsed.declarations.find? (fun raw => raw.name.toSite.key == d.name.toSite.key)
    unless !d.isPublic && original.any (Resident.candidateRole s.unit.parsed.declarations) do
      s.problem d.name "S_OPERATION" "pending duties require a single private source module"
  | .resource (some fin) =>
    let provided := ds[fin.text]?.any fun a => a.decl.value matches .function {body := .provider .., ..}
    if d.isPublic && !provided then s.problem fin "S_RESOURCE" "public resource requires an explicit checked finalizer"
  | .sum variants =>
    let owning := variants.any (fun (_, fields) => (fields.flatMap leaves).any (isResource ds ·.text))
    for (_, fields) in variants do
      let owners := (fields.flatMap leaves).filter (isResource ds ·.text)
      if owning then
        if d.isPublic then
          for field in fields do closed ds s d.name field
        unless owners.size ≤ 1 && (owners.isEmpty || fields.size ≤ 2) &&
            fields.all (fun field => isOwnerRef ds field || isScalarRef ds field) && owners.all (fun ref =>
            (ds[ref.text]?).any fun a => a.decl.isPublic == d.isPublic &&
              a.owner.unit.parsed.name.text == s.unit.parsed.name.text &&
              (a.decl.value matches .resource (some _))) do
          s.problem d.name "S_UNSUPPORTED" "module owning outcomes require one same-module ordinary owner of matching visibility and at most one scalar"
      for field in fields do
        if (field matches .result ..) || (leaves field).any (fun t => isSum ds t.text) then
          s.problem d.name "S_UNSUPPORTED" "named module outcomes require scalar payloads"
        if d.isPublic then closed ds s d.name field
  | .function f => checkFunction ds s d f
  | _ => pure ()

structure ForwardState where
  resolved : Std.HashMap String FunctionDecl := {}
  active : Std.HashSet String := {}
  work : Nat := 0
  deriving Inhabited

structure Forwards where
  declarations : Declarations
  mutableBytes : Bool
  count : Bool

/-- Expand a forward once and memoize its checked signature. The generated call
    still targets the immediate alias so sharing and dependency information survive. -/
partial def Forwards.resolve (ctx : Forwards) (name : String) : StateT ForwardState (Except String) FunctionDecl := do
  if let some f := (← get).resolved[name]? then return f
  let a := ctx.declarations.get! name
  let d := a.decl
  let s := a.owner
  let .function f := d.value | s.problem d.name "S_FORWARD" "forwarding requires a function"
  let .forwarding target bindings := f.body | return f
  if (← get).active.contains name then s.problem d.name "S_FORWARD" "cyclic forwarding declarations are unsupported"
  modify fun st => {st with active := st.active.insert name}
  let targetDecl := (ctx.declarations.get! target.text).decl
  let targetFn ← ctx.resolve target.text
  let owningInput := targetFn.params.any (fun p => p.type.any (publicOwningOutcome ctx.declarations))
  let owningResult := targetFn.result.any (publicOwningOutcome ctx.declarations)
  -- A zero-binding alias only copies an already public provider contract.
  -- The resolved S-MODULE-014 gate still checks its exact stored nominal,
  -- one take owner and scalar extras; no new provider authority is inferred.
  let directOwningProvider := bindings.isEmpty && targetDecl.isPublic &&
    (targetDecl.value matches .function {body := .provider ..,..})
  if owningInput || (owningResult && !directOwningProvider) then
    s.problem target "S_UNSUPPORTED" "owning outcome forwarding requires a separate Source carrier profile"
  if targetFn.params.any (fun p => p.type.any (·.spelling == "Words")) then
    unless targetDecl.value matches .function {body := .statements _, ..} do
      s.problem target "S_FORWARD" "Words forwarding requires a direct defined Source target"
  if ctx.mutableBytes && !targetFn.params.any (fun p => p.type.any (·.spelling == "Bytes")) then
    s.problem target "S_VIEW" "mutable byte forwarding requires a byte target"

  let formals := targetFn.params.foldl (fun names p => names.insert p.name.text) ({} : Std.HashSet String)
  let mut bound : Std.HashMap String Expr := {}
  for (formal,x) in bindings do
    unless formals.contains formal.text do s.problem formal "S_FORWARD" "unknown forwarding formal"
    bound := bound.insert formal.text x
  let work := (← get).work + 2 * targetFn.params.size - bound.size
  if work > 8192 then s.problem d.name "S_LIMIT" "forwarding elaboration budget exceeded"
  let mut params := #[]
  let mut args := #[]
  for p in targetFn.params do
    let some ty := p.type | s.problem target "S_SIGNATURE" "forwarding target requires closed parameter contracts"
    if let some x := bound[p.name.text]? then
      if (ty matches .result ..) || ["Bytes","Words"].contains ty.spelling || isSum ctx.declarations ty.spelling then
        failAt s.unit.label x.site "S_FORWARD" "forwarding literals require scalar parameter contracts"
      args := args.push x
    else
      -- Generated arguments share the alias declaration's location and keep
      -- distinct identities in the type and ownership checkers.
      let arg := {d.name with text := p.name.text,ordinal := args.size + 1}
      if ty.spelling == "Words" && p.mode != .view then
        s.problem arg "S_VIEW" "Words forwarding requires an exact readonly access contract"
      if ty.spelling == "Bytes" && (!([ParamMode.view,.edit].contains p.mode) || (!ctx.mutableBytes && !ctx.count)) then
        s.problem arg "S_VIEW" "byte forwarding requires a checked byte-library access contract"
      params := params.push {p with name := arg}
      args := args.push (.name arg)
  let body := FunctionBody.statements #[.ret d.name.toSite (some (.call target args))]
  let fn := {f with params, result := targetFn.result, body}
  checkResultName ctx.declarations s d fn
  modify fun st => {st with resolved := st.resolved.insert name fn, active := st.active.erase name, work}
  return fn

end Vive.Surface.Resolve
