-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.RecordShapes
import Vive.Surface.Syntax.Scope

/-! Project one stored field or traverse a complete layout for construction
    and comparison. -/
namespace Vive.Surface.Frame

/-- A subscript can address a resident, borrow a byte descriptor or
    read a value through a typed view. -/
inductive ElementKind where
  | resident
  | descriptor
  | view
  deriving DecidableEq

def residentStore (kind : String) : Bool :=
  kind == "buffer" || kind == "slots" || kind == "cell" || kind == "mutslice"

def residentBorrow (kind : String) : String :=
  if residentStore kind then kind ++ ".borrow" else kind ++ ".get"

def residentExchange (kind : String) (nested : Bool) : Bool :=
  if kind == "array" || kind == "buffer" then nested else residentStore kind

def RecordShapes.hostField? (shapes : RecordShapes) (ty field : String) : Option String := do
  let shape ← shapes.declared? ty
  let .host _ fields := shape.layout | none
  return (shapes.fieldNames shape).resolve (← fields.byName.get[field]?)

private def RecordShapes.applied (shapes : RecordShapes) (ty : String) (throughRef := false) :
    Except String (String × RecordShape × List (String × String)) := do
  let app ← shapes.application (unanchored ty)
  let (name,args) ← if throughRef then shapes.dereference app else pure app
  let some shape := shapes.lookup? name | throw s!"unknown record '{name}'"
  return (name,shape,← bindTypeArguments name shape.parameters args)

def RecordShape.fields (shape : RecordShape) (name : String) (tag : Option String) :
    Except String (List (String × String)) :=
  match tag with
  | some n => (shape.case? n).elim (throw s!"unknown {name} alternative '{n}'") pure
  | none => shape.product.elim (throw s!"'{name}' has no visible product fields") (pure ∘ ProductFields.ordered)

private def RecordShapes.nestedPosition (shapes : RecordShapes) (root child : String) : String :=
  let key := child.takeWhile (· != '<')
  if (shapes.lookup? key).any (·.anchored) then child ++ "@" ++ root else child

/-- Constructors and projections use the same field types and view origins.
    A position reached via a field still needs that field's own reference. -/
def RecordShapes.fieldTypes (shapes : RecordShapes) (shape : RecordShape) (ty : String)
    (bindings fields : List (String × String)) : Except String (List (String × String)) := do
  let fields ← specializeFields bindings fields (shapes.fieldNames shape)
  match shape.anchor with
  | .single none =>
    let [_,root] := ty.splitOn "@" | return fields
    return fields.map fun (field,child) => (field,shapes.nestedPosition root child)
  | .paired first second =>
    let [_,roots] := ty.splitOn "@" | return fields
    let [a,b] := roots.splitOn "&" | return fields
    return fields.map fun (field,child) =>
      (field, if field == first then child ++ "@" ++ a else
              if field == second then child ++ "@" ++ b else child)
  | _ => return fields

def RecordShapes.fields (shapes : RecordShapes) (ty : String) (tag : Option String := none) : Except String (List (String × String)) := do
  let (name,shape,bindings) ← shapes.applied ty
  shapes.fieldTypes shape ty bindings (← shape.fields name tag)

/-- Repetition can share a temporary only if it can be copied and forgotten. -/
inductive ZeroShape where
  | factory (ty ctor : String)
  | scalar (ty : String) (kind : Core.Ty)
  | store (ty kind : String)
  | array (ty : String) (element : ZeroShape)
  | freshArray (ty : String) (element : ZeroShape)
  | record (ty : String) (fields : List ZeroShape)
  deriving Inhabited

def ZeroShape.ty : ZeroShape → String
  | .factory t _ | .scalar t _ | .store t _ | .array t _ | .freshArray t _ | .record t _ => t

/-- Type arguments keep their calling scope. Box<Box<word>> is finite,
    but Box declaring another Box inline would recurse. -/
private partial def RecordShapes.foldLayout (shapes : RecordShapes) (operation ty : String)
    (leaf : String → Option α)
    (node : String → String → List String → Option RecordShape →
      (String → Except String α) → Except String α) : Except String α :=
  visit ty [] [] []
where
  visit (t : String) (types : List (String × String)) (env : List (String × Thunk (Except String α)))
      (parents : List String) : Except String α := do
    if let some arg := env.lookup t then return ← arg.get
    let ty ← if types.isEmpty then pure t else specializeType types t
    if let some x := leaf ty then return x
    let (name,args) ← shapes.application t
    if args.isEmpty && name != t then
      if let some arg := env.lookup name then return ← arg.get
    let inside := fun a => visit a types env parents
    let some shape := shapes.lookup? name | node ty name args none inside
    if parents.contains name then throw s!"recursive layout in {operation} for '{ty}'"
    let bindings ← bindTypeArguments name shape.parameters args
    let actual ← specializeFields types bindings
    let next := bindings.map fun (p,a) => (p, Thunk.mk fun _ => inside a)
    let names := shapes.fieldNames shape
    node ty name args (some shape) fun child => visit (names.resolve child) actual next (name::parents)

def RecordShapes.zeroShape (shapes : RecordShapes) (ty : String)
    (factory? : String → Except String (Option String))
    (repeatable : String → Bool := fun _ => true) : Except String ZeroShape :=
  shapes.foldLayout "..0" ty (fun t => ZeroShape.scalar t <$> shapes.scalar? t)
    fun ty name args shape inside => do
      let array := fun elem => do
        let item ← inside elem
        return if repeatable item.ty then ZeroShape.array ty item else .freshArray ty item
      if let ("array", [elem,_]) := (name,args) then return ← array elem
      if name == "buffer" || name == "slots" then return .store ty name
      if let some target ← factory? ty then return .factory ty target
      let some shape := shape | throw s!"provide an initial value for '{ty}'"
      if let .indexed kind elem := shape.layout then
        if kind == "array" then return ← array elem
        if kind == "buffer" || kind == "slots" then return .store ty kind
      unless (shape.layout matches .product true _) || (shape.forget && !(shape.layout matches .host ..)) do
        throw s!"..0 cannot create an owning field of type '{ty}'"
      let some fields := shape.product | throw s!"..0 needs visible product fields for '{ty}'"
      return .record ty (← fields.ordered.mapM fun f => inside f.2)

/-- A leaf has its specialized storage type and a field path relative to the
    operand. Flatten in declaration order so one mismatch skips the rest. -/
def RecordShapes.comparisonLeaves (shapes : RecordShapes) (ty : String) (isProduct : String → Bool) :
    Except String (List (List String × String)) :=
  shapes.foldLayout "comparison" (unanchored ty) (fun t => if isProduct t then none else some [([],t)])
    fun ty name args shape inside => do
      if let ("ref",[target]) := (name,args) then return ← inside target
      let some fields := shape.bind RecordShape.product | throw s!"comparison needs visible product fields for '{ty}'"
      let mut paths := #[]
      for (field,child) in fields.ordered do
        for (path,ty) in ← inside child do
          paths := paths.push (field::path,ty)
      return paths.toList

def RecordShapes.referent? (shapes : RecordShapes) (ty : String) : Option RecordShape := do
  shapes.lookup? (← shapes.referred? ty).1

@[inline] def RecordShapes.projectField (shapes : RecordShapes) (ty field : String)
    (throughRef := true) : Except String String := do
  let (_,shape,bindings) ← shapes.applied ty throughRef
  let some child := shape.field? field | throw s!"unknown field '{field}'"
  let child := (shapes.fieldNames shape).resolve child
  if bindings.isEmpty then pure child else specializeType bindings child

/-- A projected place keeps its specialized field type through nested
    records and a shared reference to the enclosing object. -/
@[specialize] def RecordShapes.projectWith (shapes : RecordShapes) (name : α → String)
    (layout? : String → α → Option String) (ty : String) (path : List α) : Except String String := do
  let mut parent := ty
  let mut throughRef := true
  for key in path do
    if let some child := layout? parent key then parent := child
    else parent ← shapes.projectField parent (name key) throughRef
    throughRef := false
  return parent

def RecordShapes.project (shapes : RecordShapes) (ty : String) (path : List String) : Except String String :=
  shapes.projectWith id (fun _ _ => none) ty path

def descriptorField (name : String) : Bool :=
  name == "len" || name == "capacity" || name == "tag"

/-- Expand an exposed name to its stored path. The cell's descriptor
    keeps its own properties. A selected field in the resident still
    passes through the child that declared it. -/
def RecordShapes.owner? (shapes : RecordShapes) (ty : String) (access : MemberAccess) : Option MemberOwner := do
  let app ← shapes.referred? ty
  if let .field name := access then
    if let some child := (shapes.lookup? app.1).bind (fun row => row.selectors.byName.get[name]?) then
      return {child := some child}
    guard (!descriptorField name)
  let ("cell",elem) ← shapes.indexedApp? app | none
  match access with
  | .field name =>
    let row ← shapes.referent? elem
    let child := row.selectors.byName.get[name]?
    guard (child.isSome || (row.field? name).isSome)
    return {resident := some elem,child}
  | .window =>
    let (kind,_) ← shapes.indexed? elem
    guard (kind == "array" || kind == "buffer")
    return {resident := some elem}

/-- A descriptor property reads the enclosing place. A product field
    with the same spelling is an ordinary projection. -/
def RecordShapes.residentField? (shapes : RecordShapes) (ty : String) (path : List String)
    (layout : String → Bool := fun _ => false) : Except String (Option String) :=
  match shapes.project ty path with
  | .ok field => .ok (some field)
  | .error msg =>
    if path.getLast?.any (fun name => descriptorField name || (EncodingPart.ofName? name).isSome || layout name) then .ok none
    else .error msg

/-- Resolve the selector once for all its arms. Bind field types only
    when the arm opens, retaining the enclosing loan for nested positions. -/
structure VariantShape where
  name : String
  value : String
  shared : Bool
  cases : Std.HashMap String (List (String × String))
  bindings : List (String × String)
  names : TypeNames

def RecordShapes.variant? (shapes : RecordShapes) (ty : String) : Option VariantShape := do
  let app ← (shapes.application (unanchored ty)).toOption
  let shared := app.1 == "ref"
  let value := if shared then app.2.head! else ty
  let (name,args) ← (shapes.dereference app).toOption
  let shape ← shapes.lookup? name
  let .variant cases := shape.layout | none
  let bindings ← (bindTypeArguments name shape.parameters args).toOption
  return {name,value,shared,cases,bindings,names := shapes.fieldNames shape}

def VariantShape.fields (v : VariantShape) (tag : String) (display : String → String := id) :
    Except String (List (String × String)) := do
  let some fields := v.cases[tag]? | throw s!"unknown {display v.name} alternative '{tag}'"
  specializeFields v.bindings fields v.names

/-- An opened nested position retains the same root as its enclosing case.
    A plain reference instead gets its origin from the checked match edge. -/
def RecordShapes.caseType (shapes : RecordShapes) (value : String) (shared : Bool) (field : String) : String := Id.run do
  if shared then return "ref<" ++ field ++ ">"
  let [_,root] := value.splitOn "@" | return field
  return shapes.nestedPosition root field

end Vive.Surface.Frame
