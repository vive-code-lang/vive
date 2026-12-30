-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Identifier.Qualified
import Vive.Core.Requirements.Structural
import Vive.Surface.Frame.CallScope.Index
import Vive.Surface.Frame.Dimensions
import Vive.Surface.Frame.Family.Private
import Vive.Surface.Frame.Operands.Paths
import Vive.Surface.Frame.Projection

/-! Resolve the declared storage of places without evaluating them. -/
namespace Vive.Surface.Frame

/-- A storage group stays intact until Core expands its private members. -/
def frameOperand (slot : Source.Formal → String) : Source.Field → String
  | .slot f => slot f
  | .group marker => FrameSyntax.storageKey marker
  | .capability marker => marker

def frameKey := frameOperand Source.Formal.name

/-- Types are keyed by physical place. Resolve a source name just once,
    before projecting fields of its declared record. -/
def RecordShapes.placeType? (shapes : RecordShapes) (types : Std.HashMap String String)
    (name : String) : Option String := do
  if let some ty := types[name]? then return ty
  if Core.ByteLiterals.quoted name then
    guard (name.back == '"')
    return "bytes"
  guard (name.contains '.')
  let root :: fields := name.splitOn "." | none
  (shapes.project (← types[root]?) fields).toOption

/-- A position anchored via a field wraps a single child. Use the
    callee's actual shared view for the duration of an edit. -/
def RecordShapes.positionEdit? (shapes : RecordShapes) (types : Std.HashMap String String)
    (actual : String → Option String) (f : Source.Formal) (arg : String) : Option (String × String) := do
  guard (f.mode == .edit)
  let (root,field) ← Identifier.qualified arg
  let [_,src] := (← f.type).splitOn "@" | none
  let view ← actual src
  let ty ← shapes.placeType? types root
  guard ((← shapes.referent? ty).anchor matches .single (some _))
  let [(member,kind)] ← (shapes.fields ty none).toOption | none
  guard (member == field)
  return (root,kind ++ "@" ++ view)

/-- A lexical name for an indexed item carries the type of the item,
    while its stored root keeps the collection type. -/
def RecordShapes.indexedAliasType? (shapes : RecordShapes) (aliases : NamedPlaces)
    (name : String) : Option String := do
  guard (!aliases.isEmpty)
  let root :: fields := name.splitOn "." | none
  let path ← aliases[root]?
  guard (!path.items.isEmpty)
  (shapes.project path.ty fields).toOption

/-- Observe the declared type, never the subscript or the contents.
    Opened fields have physical bindings. Resolve the entire named prefix
    in that scope before walking any indexing and borrow operations. -/
def RecordShapes.placeEvidence (shapes : RecordShapes) (lookup : String → Option String)
    (place : Expr) (opened := false) := walk place []
where
  step : String → Expr → Option String
    | ty, .field _ f => (shapes.projectField ty f.text).toOption
    | ty, .index .. => (shapes.indexed? ty).map Prod.snd
    | ty, _ => -- Only a borrow remains on the path.
      let ty := unanchored ty
      some (if (shapes.application ty).toOption.any (·.1 == "ref") then ty else "ref<" ++ ty ++ ">")
  resolve (name : String) : List Expr → Option String
    | .field _ f :: rest => resolve (name ++ "." ++ f.text) rest
    | path => do path.foldlM step (← lookup name)
  walk : Expr → List Expr → Option String
    | .name t, path => do
      guard (!t.isColumn)
      if opened then resolve t.text path else path.foldlM step (← lookup t.text)
    | e@(.field base _), path | e@(.index base ..), path => walk base (e :: path)
    | e@(.unary op base), path =>
      if op.text == "edit" || op.text == "move" then walk base path
      else if op.text == "&" then walk base (e :: path) else none
    | _, _ => none

def RecordShapes.shapeOf? (shapes : RecordShapes) (lookup : String → Option String)
    (place : Expr) : Option RecordShape := do
  shapes.referent? (← shapes.placeEvidence lookup place)

/-- Only a window or selected member needs a typed resolver. -/
def RecordShapes.usesSelectors (shapes : RecordShapes) (names : Std.HashSet String) : Bool :=
  let keys := shapes.selectedNames
  if names.contains "[" then true
  else if keys.isEmpty then false
  else if keys.size ≤ names.size then keys.any names.contains else names.any keys.contains

namespace Callables

/-- An index containing only indirect layouts projects its aliases on demand. -/
def layoutScope? (s : Callables) (shapes : RecordShapes) :=
  if s.aliases.isEmpty || (shapes.indirect.isSome && shapes.direct.isEmpty) then none else some s.typeScope

/-- Preserve written type arguments while projecting a prepared alias. -/
def aliasShape? (s : Callables) (shapes : RecordShapes) (name : String) (decl : List String × Core.Ty) :=
  let (params,ty) := decl
  let opened := if AliasScope.projects ty then s.aliasScope.bind (fun scope => scope.projected.get[name]?) else none
  shapes.preparedAlias? params (opened.elim ty AliasProjection.body)

/-- Resolve every prepared body against the original layouts. Only a
    local or peer layout can expose more fields than a published alias. -/
def aliasShapes (s : Callables) (shapes : RecordShapes) : RecordShapes :=
  let aliasScope := s.aliasScope
  match s.layoutScope? shapes with
  | none => {shapes with aliasScope}
  | some types =>
    -- Specialization changes types. The target layout already indexed every field name.
    let direct := types.foldAliases (fun out name decl =>
      (s.aliasShape? shapes name decl).elim out (out.insert name)) shapes.direct
    {shapes with direct,aliasScope}

/-- A collection or its element can use a forward alias. The type
    scope resolves the alias. Field visibility comes from this file. -/
def indexedElement? (s : Callables) (shapes : RecordShapes) (ty : String) : Option (String × String) := do
  let indexed := shapes.indexed? ty
  if s.aliases.isEmpty then return ← indexed
  let alias? := fun name : String => s.typeScope.alias? (name.takeWhile (· != '<'))
  let some (kind,elem) := indexed | do
    guard (alias? (unanchored ty)).isSome
    shapes.indexed? (s.spelling (← s.storageType? ty))
  if let some (_, .named ..) := alias? elem then
    if (shapes.declared? (Text.before elem '<')).isNone then return (kind,s.spelling (← s.storageType? elem))
  return (kind,elem)

def elementKind (s : Callables) (kind elem : String) : ElementKind :=
  if kind == "view" then .view
  else if kind == "slice" && s.storageType? elem == some .bytes then .descriptor
  else .resident

/-- Select the borrowed representation after resolving aliases and their arguments. -/
def hostType? (s : Callables) (ty : String) : Option Core.Ty :=
  if ty == "word" then some .word
  else if ty == "bool" then some .boolean
  else if ty == "str" then some (.host .text)
  else (s.storageType? ty).filter (· matches .word | .boolean | .host _)

/-- Accessors name host declarations. Intermediate slots inhabit the
    caller's scope, like other stored fields. -/
def hostStorage (s : Callables) (ty : Core.Ty) :=
  if s.captured.isEmpty then ty.spelling else s.captured.resolve ty.spelling

def zeroFactory (calls : Callables) (ty : String) : String :=
  let name := Source.Targets.name ty
  Source.Targets.withName ty name calls.emptyOwners[name]!

/-- Native disposal belongs to the nominal record even through a type alias. -/
def hasDisposer (calls : Callables) (ty : String) : Bool := Id.run do
  let some (.named n _) := calls.storageType? ty | return false
  let some (d :: _) := calls.typeOrigins[n]? | return false
  let (_,_, "record" :: _ :: fields) := Source.recordModifiers d.words | return false
  return (Source.recordMembers fields).disposer.isSome

/-- The grant names its worker. Its arguments keep the caller's
    parameters distinct from nominals reached through an alias. -/
def emptyWorker? (calls : Callables) (ty : String) (explicit : Bool) : Option String := do
  guard (!calls.emptyOwners.isEmpty)
  let .named name args ← calls.storageType? ty | none
  let worker ← calls.emptyOwners[name]?
  guard (explicit || !calls.localFills.contains name)
  return calls.spelling (.named worker args)

/-- Structural uses can inspect a nominal declaration even when this file
    has no permission to project its fields. -/
private def fields? (calls : Callables) (shapes : RecordShapes)
    (permitted : RecordShape → Bool) (name : String) (args : List Core.Ty) : Option (List Core.Field) := do
  let shape ← shapes.declared? name <|> (calls.typeOrigins.getD name []).findSome? fun header =>
    (({} : RecordShapes).add header.words).lookup? name
  guard (permitted shape)
  let bindings := shape.parameters.zip args
  (← shape.payloadTypes.get).mapM fun (field,t) => do
    return {name := field, ty := ← (calls.typeScope.resolveExpr bindings t).toOption}

private def useParams? (calls : Callables) (shapes : RecordShapes)
    (permitted : RecordShape → Bool) (ty : Core.Ty) : Option (List String) :=
  ty.useFields (calls.fields? shapes permitted)

/-- Parameters still requiring copy and forget permissions for a snapshot. -/
def snapshotParams? (calls : Callables) (shapes : RecordShapes) (ty : Core.Ty) :=
  calls.useParams? shapes (fun r => r.duplicate && r.forget) ty

def zeroLayout (calls : Callables) (shapes : RecordShapes) (ty : String) : Except String ZeroShape :=
  shapes.zeroShape ty (fun ty => pure (calls.emptyWorker? ty false)) fun element =>
    ((calls.storageType? element).bind (calls.snapshotParams? shapes)).any (·.all shapes.scalarParam)

@[inline] def canSkipDrop (calls : Callables) (shapes : RecordShapes) (reader : Bool) (ty : String) :=
  (calls.storageType? ty).any fun t =>
    (reader && t.isBorrowed) ||
      (calls.useParams? shapes RecordShape.forget t).any (·.all shapes.scalarParam)

def canForget (calls : Callables) (shapes : RecordShapes) (ty : String) := calls.canSkipDrop shapes false ty

/-- A refused tuple unwinds disposable values. Never require a disposer
    from a resource or an unconstrained type parameter. -/
def needsTupleDrop (calls : Callables) (shapes : RecordShapes) (ty : String) : Bool :=
  !calls.canSkipDrop shapes true ty && (calls.storageType? ty).any fun t =>
    (t.collectParams fun
      | .named n args => do
          guard (!(calls.typeOrigins.getD n []).any fun h =>
            (Source.recordModifiers h.words).2.2.head? == some "resource")
          return .fields (← calls.fields? shapes (fun _ => true) n args)
      | u => u.dropStep []).any (·.all shapes.scalarParam)

/-- A backedge can revisit a fresh scalar place or an unbound, forgettable
    value. Core checks that all loans have ended before the clear. -/
def clearOnReentry (calls : Callables) (shapes : RecordShapes) (ty : String)
    (singleVisit scratch : Bool) : Bool :=
  !singleVisit && (shapes.isScalar ty ||
    (scratch && !ty.contains '@' && calls.canForget shapes ty))

/-- Select stored fields before specializing aliases. Reuse the complete
    child layout when visible. A wildcard includes only the names
    available to the parent's declaring file. -/
def layouts (calls : Callables) (shapes : RecordShapes) (locals : Callables := {}) :=
  let names := fun (row : RecordShape) ty => Id.run do
    let scope := (calls.aliasScope.bind fun f => f.get.toOption).getD {}
    let .ok (.named name _) := scope.resolve row.parameters ty | return []
    -- An imported family cannot borrow the instantiating file's peer grant.
    if row.selectionSite?.all (·.issuedIn.isSome) then
      if let some (.product _ fields) := (shapes.declared? name).map RecordShape.layout then
        return fields.ordered.map Prod.fst
    let some (h :: _) := locals.typeOrigins[name]? <|> calls.typeOrigins[name]? | return []
    return productNames h row.selectionSite?
  calls.aliasShapes (shapes.withChildNames names)

/-- A bare reference names its referent. The new loan retains the
    original reference just like a projection with a nonempty path. -/
def reborrows (calls : Callables) (ty : String) : Bool :=
  "ref<".isPrefixOf ty || (calls.aliasScope.isSome && (calls.storageType? ty matches some (.ref _)))

def residentResult? (calls : Callables) (read : ResidentRead) (ty : Core.Ty) : Option String := do
  let loan := read matches .loan
  let elem ← match if loan then ty.referent else ty with
    | .buf e | .slots e | .cell e | .compact e => some e
    | _ => none
  return calls.spelling (if loan then .ref elem else elem)

def itemType? (calls : Callables) (read : ResidentRead) (store : Option String) : Option String :=
  (store.bind calls.storageType?).bind (calls.residentResult? read)

def residentType? (calls : Callables) (ty : String) : Option String := do
  match ← calls.storageType? ty with
  | .array _ elem | .buf elem | .slots elem | .cell elem | .view true elem | .named "mutslice" [elem] =>
    return calls.spelling elem
  | _ => none

/-- Resolve the constructor at its token. Each explicit argument was bound
    at the token that supplied it before the parser joined the spelling. -/
def appliedAt? (s : Callables) (t : Token) (spelling : String) : Option String := do
  let root := Source.Targets.name spelling
  let key ← s.typeAt? t.toSite ((t.privateSpelling? root).getD root)
  if root == spelling then return key
  return key ++ s.nominals.annotation (spelling.drop root.length)

/-- Headers use indexed counts. The expanded body evaluates counts
    after static substitution, while each token still has its owner. -/
def typeName? (s : Callables) (bindCounts := Dimension.lookup s.nominals) : Option TypeLookup :=
  if s.definitions.isEmpty then Dimension.pending? s.nominals bindCounts
  else
    let parameter := bindParameter s.bodySites fun site n => (s.nominalsAt site).nominal? n
    let frameNames? := fun site => (s.scopeAt? site).map fun scope name => scope.nominals[name]?
    some {bindCounts s.typeAt? with parameter,frameNames?}

def localTypes? (s : Callables) (name : String) : Option TypeLookup := do
  let resolve ← s.typeName?
  unless name.contains '<' do return resolve
  let c ← s.own[Source.Targets.name name]?
  guard (!c.binders.isEmpty)
  return resolve.shadow c.binders

def enter (s : Callables) (name : String) (shapes : RecordShapes) : Callables × RecordShapes := Id.run do
  if !name.contains '<' then return (s,shapes)
  let .ok proc := Core.declaredProc name | return (s,shapes)
  let nominals := proc.params.foldl (fun ns n => ns.erase n) s.nominals
  let captured := TypeNames.captures proc.params fun n => shapes.direct.contains n || s.nominals.lookup? n == some n
  return ({s with nominals,captured,parameters := proc.params,parameterScope? := s.localTypes? name},
          {shapes with procedure? := some proc,captured,scalarSlots := {}})

end Callables

end Vive.Surface.Frame
