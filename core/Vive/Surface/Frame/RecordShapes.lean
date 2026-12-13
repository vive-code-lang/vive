-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.Syntax.Alternatives
import Vive.Source.Syntax
import Vive.Surface.Frame.TypeAnnotation
import Vive.Surface.Frame.TypeNames

/-! Inventory of visible declarations. An alias keeps its source parameters
    and the projections its target makes available in this file. -/
namespace Vive.Surface.Frame

/-- Share declaration order and an on-demand name index across all instances.
    Looking up one field never specializes its siblings. -/
structure ProductFields where
  private mk ::
  ordered : List (String × String)
  byName : Thunk (Std.HashMap String String)

def ProductFields.ofList (rows : List (String × String)) : ProductFields :=
  ⟨rows, Thunk.mk fun _ => Std.HashMap.ofList rows⟩

instance : Inhabited ProductFields := ⟨.ofList []⟩

/-- Only a complete product permits positional operations. An opaque
    product can still expose individual readable fields. -/
inductive RecordLayout where
  | opaque (readable : ProductFields)
  | product (plain : Bool) (fields : ProductFields)
  | host (name : String) (fields : ProductFields)
  | variant (cases : Std.HashMap String (List (String × String)))
  | indexed (kind element : String)
  | reference (target : String)
  /-- An atomic type or a parameter forwarding the entire type argument. -/
  | atom (ty : Core.Ty)
  deriving Inhabited

inductive RecordAnchor where
  | ordinary
  | single (via : Option String)
  | paired (left right : String)

private def recordAnchor (members : Source.RecordMembers) : RecordAnchor :=
  if let some (a,b) := members.paired then .paired a b
  else if members.anchor.isSome then .single members.viaField else .ordinary

structure RecordShape where
  parameters : List String
  layout : RecordLayout
  constructorDefaults : List (String × Int) := []
  selectors : ProductFields := default
  anchor : RecordAnchor := .ordinary
  forget : Bool := false
  duplicate : Bool := false
  payloadTypes : Thunk (Option (List (String × Core.TypeExpr))) := Thunk.pure (some [])

instance : Inhabited RecordShape := ⟨{parameters := [], layout := default}⟩

def RecordShape.anchored (s : RecordShape) := s.anchor matches .single _

def RecordShape.product (shape : RecordShape) : Option ProductFields :=
  match shape.layout with
  | .product _ fields | .host _ fields => some fields
  | _ => none

def RecordShape.visible (shape : RecordShape) : Option ProductFields :=
  match shape.layout with
  | .opaque fields => some fields
  | _ => shape.product

def RecordShape.field? (shape : RecordShape) (key : String) : Option String := do
  (← shape.visible).byName.get[key]?

def RecordShape.case? (shape : RecordShape) (tag : String) : Option (List (String × String)) := do
  let .variant cases := shape.layout | none
  cases[tag]?

def RecordShape.isRecord (shape : RecordShape) :=
  shape.layout matches .opaque _ | .product ..

private def RecordShape.aliasAtom (shape : RecordShape) : Option Core.Ty :=
  match shape.layout with | .atom t => some t | _ => none

def RecordShape.indexSelectors (shape : RecordShape) (names : Std.HashSet String) :=
  let add := fun (acc : Std.HashSet String) (field : String × String) => acc.insert field.1
  let names := shape.selectors.ordered.foldl add names
  shape.visible.elim names fun fields => fields.ordered.foldl add names

/-- A header inventory supplies the declaration spellings even if the
    caller can only borrow the child opaquely. Access still follows its path. -/
abbrev ChildNames := List String → String → List String

def RecordShape.resolveSelectors (shape : RecordShape) (names : ChildNames) : RecordShape :=
  if !shape.selectors.ordered.any (·.1 == "*") then shape else
    let choices := shape.selectors.ordered.flatMap fun (name,child) =>
      if name != "*" then [(name,child)] else
        let ty := shape.field? child
        (ty.toList.flatMap (names shape.parameters)).map (·,child)
    {shape with selectors := .ofList choices}

/-- A file's own and directly imported declarations take precedence.
    Consult the transitive imports only when a name is missing. -/
structure RecordShapes where
  procedure? : Option Core.ProcedureName := none
  captured : TypeNames := {}
  peerLayouts : List (String × Source.Declaration) := []
  selectedNames : Std.HashSet String := {}
  childNames? : Option ChildNames := none
  direct : Std.HashMap String RecordShape := {}
  indirect : Option (String → Option RecordShape) := none
  deriving Inhabited

def RecordShapes.declared? (scope : RecordShapes) (name : String) :=
  let name := Core.TypeExpr.nominalKey name
  scope.direct[name]? <|> scope.indirect.bind (· name)

def RecordShapes.lookup? (scope : RecordShapes) (name : String) : Option RecordShape :=
  if scope.procedure?.any (·.params.contains name) then none else scope.declared? name

def RecordShapes.fieldNames (shapes : RecordShapes) (shape : RecordShape) :=
  shapes.captured.under shape.parameters

/-- Field names and their order are independent of type arguments. -/
def RecordShapes.product? (scope : RecordShapes) (name : String) : Option (List (String × String)) := do
  let shape ← scope.lookup? name
  return (← shape.product).ordered

def RecordShapes.insert (scope : RecordShapes) (name : String) (value : RecordShape) : RecordShapes :=
  let value := scope.childNames?.elim value value.resolveSelectors
  {scope with direct := scope.direct.insert name value, selectedNames := value.indexSelectors scope.selectedNames}

def RecordShapes.includeDirect (scope provider : RecordShapes) : RecordShapes :=
  {scope with direct := scope.direct.insertMany provider.direct.toList, selectedNames := scope.selectedNames.insertMany provider.selectedNames}

/-- Complete previously imported selections and use the same inventory
    for declarations read in source order, including forward children. -/
def RecordShapes.withChildNames (scope : RecordShapes) (names : ChildNames) : RecordShapes :=
  let scope := {scope with childNames? := some names}
  if !scope.selectedNames.contains "*" then scope else
    let direct := scope.direct.map (fun _ shape => shape.resolveSelectors names)
    let selectedNames := direct.fold (fun keys _ shape => shape.indexSelectors keys) (scope.selectedNames.erase "*")
    {scope with direct,selectedNames}

private def fieldList (tokens : List String) (readableOnly := false) : Option (List (String × String)) := do
  let mut shape := #[]
  let mut readable := false
  for field in tokens do
    if Source.RecordMembers.isMarker field then
      if field == "read" then readable := true
      continue
    let [key,ty] := field.splitOn ":" | none
    if !readableOnly || readable then shape := shape.push (key,ty)
    readable := false
  return shape.toList

def productNames (words : List String) : List String := Id.run do
  let (_,_,kind :: _ :: fields) := Source.recordModifiers words | return []
  unless kind == "record" || kind == "resource" do return []
  return ((fieldList (Source.recordMembers fields).productFields).getD []).map Prod.fst

private def payloadTypes (fields : List (String × String)) : Option (List (String × Core.TypeExpr)) :=
  fields.mapM fun (name,ty) => do return (name,← (Core.TypeExpr.read ty).toOption)

/-- A client can project explicitly readable fields. Parse the complete
    hidden layout only if a structural operation needs its payload types. -/
def RecordShapes.importOpaque (shapes : RecordShapes) (raw : String) (members : Source.RecordMembers) :
    Except String RecordShapes := do
  let anchored := members.anchor.isSome
  let readable := if members.fields.contains "read" then
    (fieldList members.productFields true).getD [] else []
  if !anchored && readable.isEmpty then return shapes
  let forget := !anchored && members.paired.isNone && members.derives.contains "forget"
  let duplicate := !anchored && members.paired.isNone && members.derives.contains "copy"
  let (name,parameters) ← Core.typeApplication raw
  let layout := RecordLayout.opaque (.ofList readable)
  let types := Thunk.mk fun _ => payloadTypes ((fieldList members.productFields).getD [])
  return shapes.insert name {parameters,layout,anchor := recordAnchor members,forget,duplicate,payloadTypes := types}

def specializeFields (bindings fields : List (String × String)) (names : TypeNames := {}) :
    Except String (List (String × String)) :=
  if bindings.isEmpty && names.isEmpty then pure fields else
    fields.mapM fun (name,ty) => do
      let ty := names.resolve ty
      let ty ← if bindings.isEmpty then pure ty else specializeType bindings ty
      return (name,ty)

/-- Bind a previously declared shape at its actual generic arguments.
    Aliases preserve field names and loan origins when used for projection. -/
private def RecordShape.bind (shape : RecordShape) (name : String) (args : List String) :
    Except String RecordShape := do
  let bindings ← bindTypeArguments name shape.parameters args
  if bindings.isEmpty then return shape
  let bindFields := fun (fs : ProductFields) => ProductFields.ofList <$> specializeFields bindings fs.ordered
  let layout ← match shape.layout with
    | .opaque fs => RecordLayout.opaque <$> bindFields fs
    | .product plain fs => RecordLayout.product plain <$> bindFields fs
    | .host host fs => RecordLayout.host host <$> bindFields fs
    | .variant cases => do
      let mut bound := {}
      for (tag,fs) in cases do bound := bound.insert tag (← specializeFields bindings fs)
      pure (.variant bound)
    | other => pure other
  return {shape with layout, parameters := []}

/-- A transparent alias can select a type argument as its entire body. -/
private def RecordShape.parameterIndex? (shape : RecordShape) : Option Nat :=
  match shape.aliasAtom with
  | some (.var k) => some (shape.parameters.idxOf k)
  | _ => none

open scoped Vive.Analysis.ResultOrder in
/-- Look through a forwarded argument at the root. Keep the written
    arguments of the resulting constructor and its ordinary visibility. -/
def RecordShapes.application (shapes : RecordShapes) (ty : String) : Except String (String × List String) := do
  let app ← Core.typeApplication ty
  let some shape := shapes.lookup? app.1 | return app
  if let .reference target := shape.layout then
    let bindings ← bindTypeArguments app.1 shape.parameters app.2
    let target := (shapes.fieldNames shape).resolve target
    let target ← if bindings.isEmpty then pure target else specializeType bindings target
    return ("ref",[target])
  if app.2.isEmpty then return app
  let some i := shape.parameterIndex? | return app
  let some arg := app.2[i]? | throw (typeArityError app.1 shape.parameters app.2.length)
  shapes.application arg
partial_fixpoint

private def RecordShapes.carrier? (shapes : RecordShapes) : Core.Ty → Option Core.Ty
  | .named name args => do
    let shape ← shapes.declared? name
    let some i := shape.parameterIndex? | shape.aliasAtom
    let arg ← (args.attach)[i]?
    shapes.carrier? arg.val
  | t => if t.isScalar || (t matches .host .text | .var _) then some t else none
decreasing_by have := List.sizeOf_lt_of_mem arg.property; simp_wf; omega

@[specialize] private def hasBound (name : String) (accept : Core.TypeBound → Bool) : List (Core.TypeBound × String) → Bool
  | [] => false
  | (k,n) :: rest => (accept k && n == name) || hasBound name accept rest

def RecordShapes.integerParam (shapes : RecordShapes) (name : String) :=
  shapes.procedure?.any fun p => hasBound name (· == .integer) p.bounds

def RecordShapes.floatParam (shapes : RecordShapes) (name : String) :=
  shapes.procedure?.any fun p => hasBound name (· == .floating) p.bounds

def RecordShapes.scalarParam (shapes : RecordShapes) (name : String) :=
  shapes.procedure?.any fun p => hasBound name (· matches .integer | .floating) p.bounds

def RecordShapes.scalar? (shapes : RecordShapes) (ty : String) : Option Core.Ty := do
  if let some t := Core.TypeExpr.builtinAtom ty then return ← (some t).filter (·.isScalar)
  if ty.back != '>' then
    if shapes.scalarParam ty then return .var ty
    return ← ((shapes.lookup? ty).bind (·.aliasAtom)).filter (·.isScalar)
  let head := Text.before ty '<'
  guard (head == "range" || ((shapes.lookup? head).bind (·.aliasAtom)).isSome)
  let params := shapes.procedure?.elim [] (·.params)
  let t ← shapes.carrier? (← (Core.parseTy params ty).toOption)
  if let .var n := t then guard (shapes.scalarParam n)
  else guard t.isScalar
  return t

def RecordShapes.isScalar (shapes : RecordShapes) (ty : String) : Bool :=
  (shapes.scalar? ty).isSome

def RecordShapes.dereference (shapes : RecordShapes) (app : String × List String) :
    Except String (String × List String) :=
  match app with
  | ("ref",[target]) => shapes.application target
  | _ => pure app

private def RecordShapes.indexedApp? (shapes : RecordShapes) (app : String × List String) :
    Option (String × String) := do
  let (carrier,args) ← (shapes.dereference app).toOption
  match carrier,args with
  | "array",[elem,_] => some ("array",elem)
  | "view",[elem] | "mutview",[elem] => some ("view",elem)
  | "slice",[elem] => some ("slice",elem)
  | "buffer",[elem] | "slots",[elem] | "cell",[elem] | "mutslice",[elem] => some (carrier,elem)
  | _,_ =>
    let shape ← shapes.lookup? carrier
    let .indexed kind elem := shape.layout | none
    let elem := (shapes.fieldNames shape).resolve elem
    return (kind,← (specializeType (shape.parameters.zip args) elem).toOption)

/-- A typed index yields a copied resident. A shared reference inherits
    the indexed representation of its target. -/
def RecordShapes.indexed? (shapes : RecordShapes) (ty : String) : Option (String × String) :=
  (shapes.application (unanchored ty)).toOption.bind shapes.indexedApp?

/-- A field can bring in a nominal with the same name as an alias
    parameter. Mark only variables before specializing the target. -/
def RecordShapes.preparedAlias? (shapes : RecordShapes) (params : List String)
    (body : Core.Ty) : Option RecordShape := do
  if let some atom := shapes.carrier? body then
    return {parameters := params, layout := .atom atom}
  let key := fun n => Core.TypeExpr.parameterPrefix ++ n
  let parameters := params.map key
  let app ← (shapes.application (body.spell {parameter := key})).toOption
  if let ("ref",[target]) := app then return {parameters,layout := .reference target}
  if let some (kind,elem) := shapes.indexedApp? app then return {parameters,layout := .indexed kind elem}
  let resolved ← ((← shapes.lookup? app.1).bind app.1 app.2).toOption
  return {resolved with parameters}

private def RecordShapes.addFields (shapes : RecordShapes) (words : List String) (constructorDefaults : List (String × Int)) : RecordShapes := Id.run do
  let (_,_,words) := Source.recordModifiers words
  if let "domain" :: name :: "=" :: spec := words then
    let .ok i := Core.IntType.declared name spec | return shapes
    return shapes.insert name {parameters := [], layout := .atom (.integer i)}
  if let ["type",lhs,"=",rhs] := words then
    let .ok (alias,params) := Core.declaredName lhs | return shapes
    let .ok ty := Core.parseTy params rhs | return shapes
    let some shape := shapes.preparedAlias? params ty | return shapes
    return shapes.insert alias shape
  let kind :: type :: fields := words | return shapes
  unless ["record","resource","variant","host"].contains kind do return shapes
  let .ok (name,params) := Core.typeApplication type | return shapes
  let members := Source.recordMembers fields
  let tokens := members.fields
  let anchored := members.anchor.isSome
  let permit := fun flag => kind == "host" ||
    (kind != "resource" && !anchored && members.paired.isNone && members.derives.contains flag)
  let forget := permit "forget"
  let duplicate := permit "copy"
  let anchor := recordAnchor members
  if kind == "variant" then
    let mut cases := {}
    for row in Core.Syntax.Variants.declaredArms tokens do
      let tag :: payload := row | return shapes
      let some fs := fieldList payload | return shapes
      cases := cases.insert tag fs
    let types := Thunk.mk fun _ => payloadTypes (cases.toList.flatMap Prod.snd)
    return shapes.insert name {parameters := params, layout := .variant cases, constructorDefaults, anchor, forget, duplicate, payloadTypes := types}
  let some fs := fieldList members.productFields | return shapes
  let plainProduct := kind == "record" && !anchored && members.allocator.isNone && members.disposer.isNone
  let product := ProductFields.ofList fs
  let layout := if kind == "host" then RecordLayout.host name product else .product plainProduct product
  return shapes.insert name {parameters := params, layout, constructorDefaults, selectors := .ofList members.selectors,
                              anchor, forget, duplicate, payloadTypes := Thunk.mk fun _ => payloadTypes fs}

def RecordShapes.add (shapes : RecordShapes) (words : List String) :=
  shapes.addFields words []

def RecordShapes.declare (shapes : RecordShapes) (d : Source.Declaration) :=
  shapes.addFields d.words (d.fieldDefaults?.getD [])

end Vive.Surface.Frame
