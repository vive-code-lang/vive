-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Analysis.Unseen
import Vive.Surface.Resolve.Names
import Vive.Surface.Resident.Syntax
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

private def leaves : TypeRef → Array Token
  | .result a b => #[a,b]
  | .named t => #[t]
  | .host _ => #[]

/-- A nested by-value contract never hides who may bind its provider. Walk
    each nominal once, even for repeated fields and diamond-shaped layouts. -/
private def ownerLeaves (ds : Declarations) (ty : TypeRef) : Array Token := Id.run do
  let mut todo := (leaves ty).toList
  let mut seen : Std.HashSet String := {}
  let mut owners := #[]
  while !todo.isEmpty do
    let ref := todo.head!
    todo := todo.tail!
    if seen.contains ref.text then continue
    seen := seen.insert ref.text
    let some d := ds[ref.text]? | continue
    match d.decl.value with
    | .resource _ => owners := owners.push ref
    | .sum arms => todo := ((arms.flatMap (·.2)).flatMap leaves).toList ++ todo
    | .record fields => todo := (fields.flatMap (leaves ·.2)).toList ++ todo
    | _ => pure ()
  return owners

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

/-- Anchored-role deferral considers only declarations resolved from the same
    module as the candidate role itself. -/
private def sameModule (ds : Declarations) (s : Scope) : Array Decl := Id.run do
  let mut found := #[]
  for (_,a) in ds do
    if a.owner.unit.parsed.name.text == s.unit.parsed.name.text then
      found := found.push a.decl
  return found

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
    -- Only a same-module explicit provider acquisition of the anchored shape
    -- defers the public no-finalizer refusal. Every other public unfinalized
    -- resource stays rejected.
    if d.isPublic && !Resident.candidateAnchoredRole (sameModule ds s) d then
      s.problem d.name "S_OPERATION" "view and duty declarations must be private"
  | .resource (some fin) =>
    let provided := ds[fin.text]?.any fun a => a.decl.value matches .function {body := .provider .., ..}
    if d.isPublic && !provided then s.problem fin "S_RESOURCE" "public resource requires an explicit checked finalizer"
  | .sum variants =>
    if d.isPublic then
      for (_,fields) in variants do
        for field in fields do closed ds s d.name field
  | .record fields =>
    if d.isPublic then
      for (_,field) in fields do closed ds s d.name field
  | .function f => checkFunction ds s d f
  | _ => pure ()

structure ForwardState where
  resolved : Std.HashMap String FunctionDecl := {}
  active : Std.HashSet String := {}
  deriving Inhabited

def forwardedDecl (s : ForwardState) (d : Decl) : Decl :=
  match s.resolved[d.name.text]? with
  | some fn => {d with value := .function fn}
  | none => d

/-- A separate package signature can provide the callable grant for a
    forwarding implementation. Other aliases derive it from the callee. -/
inductive ForwardPolicy where
  | derived
  | shared

def ForwardPolicy.effects (p : ForwardPolicy) (alias callee : FunctionDecl) : Option (Array Token) :=
  match p with
  | .derived => callee.effects
  | .shared => alias.effects <|> callee.effects

/-- Construct the forwarding signature and its call to the immediate alias. -/
def applyForward (policy : ForwardPolicy) (declarations : Declarations) (a : Authored) (f : FunctionDecl)
    (target : Token) (bindings : Array (Token × Expr)) (targetFn : FunctionDecl) :
    Except String FunctionDecl := do
  let d := a.decl
  let s := a.owner
  let formals := targetFn.params.foldl (fun names p => names.insert p.name.text) ({} : Std.HashSet String)
  let mut bound : Std.HashMap String Expr := {}
  for (formal,x) in bindings do
    unless formals.contains formal.text do s.problem formal "S_FORWARD" "unknown forwarding formal"
    bound := bound.insert formal.text x
  let mut params := #[]
  let mut args := #[]
  for p in targetFn.params do
    let some ty := p.type | s.problem target "S_SIGNATURE" "forwarding target requires closed parameter contracts"
    if let some x := bound[p.name.text]? then
      if p.mode != .value || (ty matches .result ..) || isSum declarations ty.spelling then
        failAt s.unit.label x.site "S_FORWARD" "forwarding literals require scalar parameter contracts"
      args := args.push x
    else
      -- Generated arguments share the alias declaration's location and keep
      -- distinct identities in the type and ownership checkers.
      let arg := {d.name with text := p.name.text,ordinal := args.size + 1}
      params := params.push {p with name := arg}
      args := args.push (.name arg)
  let body := FunctionBody.statements #[.ret d.name.toSite (some (.call target args))]
  let fn := {f with params, result := targetFn.result, effects := policy.effects f targetFn, body}
  checkResultName declarations s d fn
  return fn

theorem hasFunction (h : (ds.get! n : Authored).decl.value = .function f) : n ∈ (ds : Declarations) := by
  apply Decidable.byContradiction
  intro miss
  rw [Std.HashMap.get!_eq_getElem!, Std.HashMap.getElem!_eq_default miss] at h
  cases h

private theorem smaller (fn : (ds.get! n : Authored).decl.value = .function f) (fresh : ¬active.contains n) :
    (Analysis.unseen (ds : Declarations).keys (active.insert n)).length < (Analysis.unseen ds.keys active).length :=
  Analysis.unseen_insert_lt (Std.HashMap.mem_keys.mpr (hasFunction fn)) fresh

/-- Expand each forward once. While descending, the active set grows by a
    previously unseen declaration. A cycle refuses at the repeated name. -/
def resolveForward (policy : ForwardPolicy) (declarations : Declarations) (name : String) :
    StateT ForwardState (Except String) FunctionDecl := fun st => do
  if let some f := st.resolved[name]? then return (f,st)
  let a := declarations.get! name
  match h : a.decl.value with
  | .function f =>
    let .forwarding target bindings := f.body | return (f,st)
    if active : st.active.contains name then
      a.owner.problem a.decl.name "S_FORWARD" "cyclic forwarding declarations are unsupported"
    else
      have _decreases := smaller (ds := declarations) h active
      let (targetFn, state) ← resolveForward policy declarations target.text {st with active := st.active.insert name}
      let fn ← applyForward policy declarations a f target bindings targetFn
      return (fn, {state with resolved := state.resolved.insert name fn, active := state.active.erase name})
  | _ => a.owner.problem a.decl.name "S_FORWARD" "forwarding requires a function"
termination_by st => (Analysis.unseen declarations.keys st.active).length
decreasing_by exact _decreases

def resolveRequest (policy : ForwardPolicy) (table : Declarations) (st : ForwardState) (name : String) : Except String ForwardState :=
  Prod.snd <$> resolveForward policy table name st

end Vive.Surface.Resolve
