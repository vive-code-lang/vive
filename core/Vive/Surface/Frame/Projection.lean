-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Aliases
import Vive.Core.Syntax.Variants
import Vive.IEEE.Bits
import Vive.Source.Syntax
import Vive.Surface.Syntax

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

/-- An opaque product exposes only named projections. Only a complete
    product permits positional operations or enumeration of its fields. -/
inductive VisibleFields where
  | hidden
  | readable (names : ProductFields)
  | product (all : ProductFields)
  deriving Inhabited

def VisibleFields.lookup? (view : VisibleFields) (key : String) : Option String :=
  match view with
  | .hidden => none
  | .readable fs | .product fs => fs.byName.get[key]?

structure RecordShape where
  constructorDefaults : List (String × Int) := []
  selectors : ProductFields := default
  parameters : List String
  visible : VisibleFields := .hidden
  alternatives : Std.HashMap String (List (String × String)) := {}
  hostName : Option String := none
  /-- A scalar type or a parameter selecting the whole type of an argument. -/
  aliasAtom : Option Core.Ty := none
  indexed : Option (String × String) := none
  anchored : Bool := false
  forget : Bool := false
  duplicate : Bool := false
  payloadTypes : Thunk (Option (List (String × Core.TypeExpr))) := Thunk.pure (some [])
  plainProduct : Bool := false

instance : Inhabited RecordShape := ⟨{parameters := []}⟩

def RecordShape.product (shape : RecordShape) : Option ProductFields :=
  match shape.visible with | .product fs => some fs | _ => none

def RecordShape.indexSelectors (shape : RecordShape) (names : Std.HashSet String) :=
  let add := fun (acc : Std.HashSet String) (field : String × String) => acc.insert field.1
  let names := shape.selectors.ordered.foldl add names
  match shape.visible with
  | .hidden => names
  | .readable fs | .product fs => fs.ordered.foldl add names

/-- A header inventory supplies the declaration spellings even if the
    caller can only borrow the child opaquely. Access still follows its path. -/
abbrev ChildNames := List String → String → List String

def RecordShape.resolveSelectors (shape : RecordShape) (names : ChildNames) : RecordShape :=
  if !shape.selectors.ordered.any (·.1 == "*") then shape else
    let choices := shape.selectors.ordered.flatMap fun (name,child) =>
      if name != "*" then [(name,child)] else
        let ty := shape.visible.lookup? child
        (ty.toList.flatMap (names shape.parameters)).map (·,child)
    {shape with selectors := .ofList choices}

/-- A file's own and directly imported declarations take precedence.
    Consult the transitive imports only when a name is missing. -/
structure RecordShapes where
  peerLayouts : List (String × Source.Declaration) := []
  selectedNames : Std.HashSet String := {}
  childNames? : Option ChildNames := none
  direct : Std.HashMap String RecordShape := {}
  indirect : Option (String → Option RecordShape) := none
  deriving Inhabited

def RecordShapes.lookup? (scope : RecordShapes) (name : String) : Option RecordShape :=
  scope.direct[name]? <|> scope.indirect.bind (· name)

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

/-- A client can project explicitly readable fields without receiving the
    ordered product used for construction and positional unpacking. -/
private def payloadTypes (fields : List (String × String)) : Thunk (Option (List (String × Core.TypeExpr))) :=
  Thunk.mk fun _ => fields.mapM fun (name,ty) => do return (name,← (Core.TypeExpr.read ty).toOption)

def RecordShapes.importOpaque (shapes : RecordShapes) (raw : String) (members : Source.RecordMembers) :
    Except String RecordShapes := do
  let anchored := members.anchor.isSome
  let readable := if members.fields.contains "read" then
    (fieldList members.productFields true).getD [] else []
  if !anchored && readable.isEmpty then return shapes
  let forget := !anchored && members.paired.isNone && members.derives.contains "forget"
  let duplicate := !anchored && members.paired.isNone && members.derives.contains "copy"
  let (name,parameters) ← Core.typeApplication raw
  let visible := if readable.isEmpty then VisibleFields.hidden else .readable (.ofList readable)
  let types := payloadTypes ((fieldList members.productFields).getD [])
  return shapes.insert name {parameters,anchored,visible,forget,duplicate,payloadTypes := types}

partial def specializeType (bindings : List (String × String)) (ty : String) : Except String String := do
  if (Core.decimalInt? ty).isSome then return ty
  if let some actual := bindings.lookup ty then return actual
  let (name,args) ← Core.typeApplication ty
  if args.isEmpty then return ty
  return name ++ "<" ++ String.intercalate "," (← args.mapM (specializeType bindings)) ++ ">"

private def RecordShape.bindings (shape : RecordShape) (name : String) (args : List String) :
    Except String (List (String × String)) := do
  unless shape.parameters.length == args.length do throw s!"wrong number of type arguments for '{name}'"
  return shape.parameters.zip args

/-- Bind a previously declared shape at its actual generic arguments.
    Aliases preserve field names and loan origins when used for projection. -/
private def RecordShape.bind (shape : RecordShape) (name : String) (args : List String) :
    Except String RecordShape := do
  let bindings ← shape.bindings name args
  if bindings.isEmpty then return shape
  let fields := fun (xs : List (String × String)) => xs.mapM fun (n,ty) => do
    return (n, ← specializeType bindings ty)
  let mut alternatives := {}
  for (tag,fs) in shape.alternatives do alternatives := alternatives.insert tag (← fields fs)
  let bindFields := fun (fs : ProductFields) => ProductFields.ofList <$> fields fs.ordered
  let visible ← match shape.visible with
    | .hidden => pure VisibleFields.hidden
    | .readable fs => VisibleFields.readable <$> bindFields fs
    | .product fs => VisibleFields.product <$> bindFields fs
  return {shape with visible, parameters := [], alternatives}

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
  if app.2.isEmpty then return app
  let some i := (shapes.lookup? app.1).bind RecordShape.parameterIndex? | return app
  let some arg := app.2[i]? | throw s!"wrong number of type arguments for '{app.1}'"
  shapes.application arg
partial_fixpoint

private def RecordShapes.carrier? (shapes : RecordShapes) : Core.Ty → Option Core.Ty
  | .named name args => do
    let shape ← shapes.lookup? name
    let some i := shape.parameterIndex? | shape.aliasAtom
    let arg ← (args.attach)[i]?
    shapes.carrier? arg.val
  | t => if t.isScalar || (t matches .var _) then some t else none
decreasing_by have := List.sizeOf_lt_of_mem arg.property; simp_wf; omega

def RecordShapes.scalar? (shapes : RecordShapes) (ty : String) : Option Core.Ty := do
  if let some t := Core.TypeExpr.builtinAtom ty then return ← (some t).filter (·.isScalar)
  if !ty.endsWith ">" then
    return ← ((shapes.lookup? ty).bind (·.aliasAtom)).filter (·.isScalar)
  let head := ty.takeWhile (· != '<')
  guard (head == "range" || ((shapes.lookup? head).bind (·.aliasAtom)).isSome)
  shapes.carrier? (← (Core.parseTy [] ty).toOption)

/-- A declared floating parameter has a scalar carrier at every instance.
    For other names, follow transparent aliases to a known scalar type. -/
def RecordShapes.isScalar (shapes : RecordShapes) (ty : String) (floatParam : Option String) : Bool :=
  floatParam == some ty || (shapes.scalar? ty).any Core.Ty.isScalar

def RecordShapes.isWord (shapes : RecordShapes) (ty : String) : Bool :=
  shapes.scalar? ty matches some .word

def RecordShapes.integerDomain? (shapes : RecordShapes) (ty : String) : Option Core.IntDomain :=
  (shapes.scalar? ty).bind Core.Ty.intDomain?

/-- Resolve the scalar carrier before interpreting the spelling as a bit
    projection. A record can itself have a field named `bits`. -/
def RecordShapes.bitType? (shapes : RecordShapes) (name : String) (floatParam : Option String := none) : Option Core.Ty := do
  if floatParam == some name then return .var name
  let ty ← shapes.scalar? name
  match ty with
  | .word | .fp _ | .octet | .integer _ => some ty
  | _ => none

def encodingWidth? : Core.Ty → Option Nat
  | .fp p => some p.width
  | ty => ty.intDomain?.map (·.rep.bits)

/-- A raw endpoint selects its type before asking the current scope to resolve it. -/
def scalarMember? (resolve : String → Option Core.Ty)
    (ty : String) (member : NumericMember) : Option ScalarEndpoint := do
  let raw := member matches .bits
  let (ty,member) ← if !raw then some (ty,member) else do
    let key := (ty.splitOn ".").getLast!
    let selected ← NumericMember.named? key
    guard (selected matches .infinity | .nan | .lower | .upper)
    pure (ty.dropRight (key.length + 1), selected)
  let scalar ← resolve ty
  match member with
  | .width => return .integer (← encodingWidth? scalar)
  | .bitMask => return .integer (2 ^ (← encodingWidth? scalar) - 1)
  | .msbMask => return .integer (2 ^ ((← encodingWidth? scalar) - 1))
  | _ => pure ()
  if let .fp p := scalar then
    match member with
    | .fractionBits => return .integer p.fractionBits
    | .exponentBits => return .integer p.exponentBits
    | .bias => return .integer p.bias
    | .infinity | .nan =>
      let bits := (if member matches .nan then IEEE.quietNaN p else IEEE.infinity p false).toNat
      return if raw then .integer bits else .floating p bits
    | _ => none
  let d ← scalar.intDomain?
  match member with
  | .lower | .upper =>
    let n := if member matches .lower then d.lo else d.hi
    return .integer (if raw then n % (UInt64.size : Int) else n)
  | .signed => return .integer (if d.rep.signed then 1 else 0)
  | _ => none

/-- Offsets are relative to the stored representation, before sign extension
    to a word. A selection ending at bit 64 needs no mask. -/
def encodingWindow? (part : EncodingPart) (ty : Core.Ty) : Option (Nat × Nat) := do
  if part matches .bits then return (0,64)
  let width ← encodingWidth? ty
  let half := width / 2
  return match part with
    | .msb => (width - 1, 1)
    | .high => (half, half)
    | .low => (0, half)
    | .bits => (0,64)

def RecordShapes.isInteger (shapes : RecordShapes) (ty : String) (wordAllowed := true) :=
  match shapes.scalar? ty with
  | some .word => wordAllowed
  | some (.integer _) | some .octet => true
  | _ => false

def RecordShapes.fixedInteger (shapes : RecordShapes) (ty : String) :=
  shapes.isInteger ty false

def RecordShapes.boolean (shapes : RecordShapes) (ty : String) :=
  shapes.scalar? ty matches some .boolean

/-- The same integer moves unchanged. A wider type preserves every
    value. Every other conversion needs a check. -/
inductive IntegerFit where
  | identity
  | wider (target : Core.IntDomain)
  | checked

def IntegerFit.promotion? : IntegerFit → Option Core.IntDomain
  | .wider d => some d
  | _ => none

@[inline] def RecordShapes.integerFit (shapes : RecordShapes) (source target : Option String) :
    IntegerFit := Id.run do
  let some u := source | return .checked
  let some v := target | return .checked
  if u == v then return .identity
  let some a := shapes.scalar? u | return .checked
  let some b := shapes.scalar? v | return .checked
  if a == b then return .identity
  let some src := a.intDomain? | return .checked
  let some dst := b.intDomain? | return .checked
  if dst.lo ≤ src.lo ∧ src.hi ≤ dst.hi then return .wider dst
  return .checked

def RecordShapes.widening? (shapes : RecordShapes) (source target : String) :=
  (shapes.integerFit (some source) (some target)).promotion?

/-- For a comparison against an in-domain literal, a total word promotion
    lets the test branch directly. Preserve contextual typing elsewhere. -/
def RecordShapes.wordTest {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (typeFor : Expr → m String) (e other : Expr) : m Bool := do
  let .literal _ n := other | return false
  unless e matches .name .. | .field .. | .index .. do return false
  let ty ← typeFor e
  return ty != "word" && (shapes.integerDomain? ty).any (fun d => d.lo ≥ 0 && d.contains n)

def wordConstructor (name : String) (logical := true) :=
  name == "Word" || (name == "word" && logical)

def RecordShapes.floatPrecision? (shapes : RecordShapes) (ty : String) : Option IEEE.Precision :=
  match shapes.scalar? ty with
  | some (.fp p) => some p
  | _ => none

def RecordShapes.floatName? (shapes : RecordShapes) (ty : String) : Option String :=
  (shapes.floatPrecision? ty).map (·.spelling)

/-- In call position, a declared procedure takes priority over a numeric type. -/
def RecordShapes.numericConstructor? {m} [Monad m] (shapes : RecordShapes)
    (bound : String → m Bool) (name : String) (words := false) : m (Option String) := do
  let ty := if shapes.fixedInteger name || (words && wordConstructor name) then some name
    else shapes.floatName? name
  if ty.isSome && (← bound name) then return none
  return ty

/-- Ambient integer leaves take a full word containing a canonical signed
    or unsigned input. Small representations fit their 32-bit leaf. -/
def floatIntegerLeaf (rep : Core.IntRep) :=
  let promoted := if rep.bits < 32 then {rep with width := .u32} else rep
  "from_" ++ promoted.spelling

def extremum (name : String) := name == "min" || name == "max"

/-- A decimal operand defaults to f64. A binary32 peer supplies a
    narrower precision. Core checks that the materialized pair agrees. -/
def RecordShapes.floatPair? (shapes : RecordShapes) (left right : String) : Option String :=
  let b := shapes.floatName? right
  if b == some "f32" then b else shapes.floatName? left <|> b

/-- A conversion can only edit through its operand. Other calls and moves
    stop the search without resolving any later names. -/
@[specialize] private def writes {m} [Monad m] (conversion : String → m Bool) : Expr → m Bool
  | .call t #[arg] => do
    if ← conversion t.text then writes conversion arg else pure true
  | .call .. => pure true
  | .unary op e => if op.text == "move" then pure true else writes conversion e
  | .propagate _ e | .field e _ => writes conversion e
  | .index a _ b | .binary _ a b => writes conversion a <||> writes conversion b
  | .window a _ b c => writes conversion a <||> writes conversion b <||> writes conversion c
  | _ => pure false

/-- Loan decisions keep every call, even a numeric conversion. -/
def mayEdit (e : Expr) := Id.run (writes (fun _ => pure false) e)

def RecordShapes.editsInput {m} [Monad m] (shapes : RecordShapes) (e : Expr)
    (resolve : String → m String) (declared : String → m Bool) : m Bool :=
  let bound := fun name => do
    if (← resolve name) != name then return true
    declared name
  writes (fun name => do
    if name.contains '.' then return false
    return (← shapes.numericConstructor? bound name true).isSome) e

/-- At most one operand needs promotion. Literal operands have no
    storage type and keep their existing contextual interpretation. -/
@[inline] def RecordShapes.integerOperands {m : Type → Type} [Monad m] (shapes : RecordShapes)
    (x y : String) (left right : Option String) (cast : String → String → Core.IntDomain → m String) :
    m (String × String) := do
  let some a := left | return (x,y)
  let some b := right | return (x,y)
  if let some d := shapes.widening? a b then return (← cast x b d,y)
  if let some d := shapes.widening? b a then return (x,← cast y a d)
  return (x,y)

/-- A shift count has its own domain. Other integer operators
    compute in the domain of one of their operands. -/
def commonArithmetic (op : String) :=
  ["+", "-", "*", "/", "%", "+%", "-%", "*%", "&", "|", "^"].contains op

private def untyped : Expr → Bool
  | .literal .. | .boolean .. | .unary _ (.literal ..) => true
  | .call t ⟨[e]⟩ => wordConstructor t.text && untyped e
  | _ => false

def RecordShapes.operandType (shapes : RecordShapes) (lhs rhs : Expr)
    (left right : String) (widen := true) : String := Id.run do
  let known (e : Expr) (ty : String) :=
    if untyped e then none else some (if ty == "bool" then "word" else ty)
  -- Preserve the left domain when two representations have equal bounds.
  let (b,a) ← if widen then
      shapes.integerOperands right left (known rhs right) (known lhs left) fun _ ty _ => pure ty
    else pure (right,left)
  if shapes.fixedInteger a then return a
  if shapes.fixedInteger b then return b
  return (shapes.floatPair? a b).getD "word"

def RecordShapes.signedInteger (shapes : RecordShapes) (ty : String) :=
  (shapes.integerDomain? ty).any (·.rep.signed)

def RecordShapes.canBeNegative (shapes : RecordShapes) (ty : String) :=
  (shapes.integerDomain? ty).any (fun d => d.lo < 0)

/-- Intervals over nonnegative domains share the word representation.
    In a signed interval, literals get the signed context and typed
    operands keep their storage type for the two pairwise promotions. -/
def intervalType (peer? : Option String) (e : Expr) (ty : String) : String :=
  match peer? with
  | none => "word"
  | some peer => if untyped e then peer else ty

/-- Preserve word promotion where both inputs already fit. A signed
    input with negative values needs a typed comparison and result. -/
def RecordShapes.extremum? (shapes : RecordShapes) (ambient : Bool) (a b : Expr)
    (x y : String) : Option String := do
  if ambient then
    if let some ty := shapes.floatPair? x y then return ty
  let ty := shapes.operandType a b x y
  guard (shapes.canBeNegative ty)
  return ty

/-- Test the evaluated operand before word promotion erases its domain. -/
def RecordShapes.extremumFits (shapes : RecordShapes) (target value : String) (source : Option String) : Bool :=
  if let some n := value.toNat? then (shapes.integerDomain? target).any (·.contains n)
  else !(source.any shapes.canBeNegative || shapes.integerFit source (some target) matches .checked)

def residentStore (kind : String) : Bool :=
  kind == "buffer" || kind == "slots" || kind == "cell" || kind == "mutslice"

def residentBorrow (kind : String) : String :=
  if residentStore kind then kind ++ ".borrow" else kind ++ ".get"

def residentExchange (kind : String) (nested : Bool) : Bool :=
  if kind == "array" || kind == "buffer" then nested else residentStore kind

private def RecordShapes.dereference (shapes : RecordShapes) (app : String × List String) :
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
    let (kind,elem) ← shape.indexed
    return (kind,← (specializeType (shape.parameters.zip args) elem).toOption)

/-- A typed index yields a copied resident. A shared reference inherits
    the indexed representation of its target. -/
def RecordShapes.indexed? (shapes : RecordShapes) (ty : String) : Option (String × String) :=
  (shapes.application ((ty.splitOn "@").head!)).toOption.bind shapes.indexedApp?

private def RecordShapes.addFields (shapes : RecordShapes) (words : List String) (constructorDefaults : List (String × Int)) : RecordShapes := Id.run do
  let (_,_,words) := Source.recordModifiers words
  if let ["type",lhs,"=",rhs] := words then
    let .ok (alias,params) := Core.declaredName lhs | return shapes
    if let some scalar := (Core.parseTy params rhs).toOption.bind shapes.carrier? then
      return shapes.insert alias {parameters := params, aliasAtom := some scalar}
    let .ok (target,args) := shapes.application rhs | return shapes
    if let some item := shapes.indexedApp? (target,args) then
      return shapes.insert alias {parameters := params, indexed := some item}
    let some shape := shapes.lookup? target | return shapes
    let .ok resolved := shape.bind target args | return shapes
    return shapes.insert alias {resolved with parameters := params}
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
  if kind == "variant" then
    let mut cases := {}
    for row in Core.Syntax.Variants.alternatives (if tokens.head? == some "=" then tokens.drop 1 else tokens) do
      let tag :: payload := row | return shapes
      let some fs := fieldList payload | return shapes
      cases := cases.insert tag fs
    let types := payloadTypes (cases.toList.flatMap Prod.snd)
    return shapes.insert name {parameters := params, alternatives := cases, anchored, forget, duplicate, payloadTypes := types}
  let some fs := fieldList members.productFields | return shapes
  let hostName := if kind == "host" then some name else none
  let plainProduct := kind == "record" && !anchored && members.allocator.isNone && members.disposer.isNone
  return shapes.insert name {constructorDefaults, parameters := params, selectors := .ofList members.selectors, visible := .product (.ofList fs), hostName, anchored, forget, duplicate, payloadTypes := payloadTypes fs, plainProduct}

def RecordShapes.add (shapes : RecordShapes) (words : List String) :=
  shapes.addFields words []

def RecordShapes.declare (shapes : RecordShapes) (d : Source.Declaration) :=
  shapes.addFields d.words (d.fieldDefaults?.getD [])

/-- A host projection uses the nominal declaration even through a local type alias. -/
def RecordShapes.hostName? (shapes : RecordShapes) (ty : String) : Option String :=
  (shapes.lookup? ty).bind (·.hostName)

def RecordShapes.hostField? (shapes : RecordShapes) (ty field : String) : Option String := do
  let shape ← shapes.lookup? ty
  guard shape.hostName.isSome
  shape.visible.lookup? field

private def RecordShapes.applied (shapes : RecordShapes) (ty : String) (throughRef := false) :
    Except String (String × RecordShape × List (String × String)) := do
  let app ← shapes.application ((ty.splitOn "@").head!)
  let (name,args) ← if throughRef then shapes.dereference app else pure app
  let some shape := shapes.lookup? name | throw s!"unknown record '{name}'"
  return (name,shape,← shape.bindings name args)

def RecordShapes.constructorFields (shapes : RecordShapes) (ty : String) (tag : Option String) :
    Except String (List (String × String) × List (String × Int)) := do
  let (name,shape,bindings) ← shapes.applied ty
  let fields ← match tag with
    | some n => shape.alternatives[n]?.elim (throw s!"unknown {name} alternative '{n}'") pure
    | none => shape.product.elim (throw s!"'{name}' has no visible product fields") (pure ∘ ProductFields.ordered)
  let fields ← if bindings.isEmpty then pure fields else
    fields.mapM fun (field,t) => do return (field,← specializeType bindings t)
  return (fields,shape.constructorDefaults)

def RecordShapes.fields (shapes : RecordShapes) (ty : String) (tag : Option String := none) : Except String (List (String × String)) := do
  return (← shapes.constructorFields ty tag).1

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
  visit ty [] []
where
  visit (t : String) (env : List (String × (String × Thunk (Except String α))))
      (parents : List String) : Except String α := do
    let concrete := fun arg => if env.isEmpty then pure arg
      else specializeType (env.map fun (p,v) => (p,v.1)) arg
    let ty ← concrete t
    if let some x := leaf ty then return x
    let (name,args) ← shapes.application t
    if args.isEmpty then
      if let some (_,arg) := env.lookup name then return ← arg.get
    let some shape := shapes.lookup? name | node ty name args none (visit · env parents)
    if parents.contains name then throw s!"recursive layout in {operation} for '{ty}'"
    let bindings ← shape.bindings name args
    let next ← bindings.mapM fun (p,a) => do
      return (p, (← concrete a, Thunk.mk fun _ => visit a env parents))
    node ty name args (some shape) (visit · next (name::parents))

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
      if let some (kind,elem) := shape.indexed then
        if kind == "array" then return ← array elem
        if kind == "buffer" || kind == "slots" then return .store ty kind
      unless shape.plainProduct || (shape.forget && shape.hostName.isNone) do throw s!"..0 cannot create an owning field of type '{ty}'"
      let some fields := shape.product | throw s!"..0 needs visible product fields for '{ty}'"
      return .record ty (← fields.ordered.mapM fun f => inside f.2)

/-- A leaf has its specialized storage type and a field path relative to the
    operand. Flatten in declaration order so one mismatch skips the rest. -/
def RecordShapes.comparisonLeaves (shapes : RecordShapes) (ty : String) (isProduct : String → Bool) :
    Except String (List (List String × String)) :=
  shapes.foldLayout "comparison" (ty.splitOn "@").head! (fun t => if isProduct t then none else some [([],t)])
    fun ty name args shape inside => do
      if let ("ref",[target]) := (name,args) then return ← inside target
      let some fields := shape.bind RecordShape.product | throw s!"comparison needs visible product fields for '{ty}'"
      let mut paths := #[]
      for (field,child) in fields.ordered do
        for (path,ty) in ← inside child do
          paths := paths.push (field::path,ty)
      return paths.toList

def RecordShapes.referent? (shapes : RecordShapes) (ty : String) : Option RecordShape := do
  let app ← (shapes.application ((ty.splitOn "@").head!)).toOption
  shapes.lookup? (← (shapes.dereference app).toOption).1

def RecordShapes.selected? (shapes : RecordShapes) (ty field : String) : Option String := do
  (← shapes.referent? ty).selectors.byName.get[field]?

/-- A projected place keeps its specialized field type through nested
    records and a shared reference to the enclosing object. -/
@[specialize] def RecordShapes.projectWith (shapes : RecordShapes)
    (layout? : String → String → Option String) (ty : String) (path : List String) : Except String String := do
  let mut parent := ty
  let mut throughRef := true
  for field in path do
    if let some child := layout? parent field then parent := child
    else
      let (_,shape,bindings) ← shapes.applied parent throughRef
      let some child := shape.visible.lookup? field | throw s!"unknown field '{field}'"
      parent ← if bindings.isEmpty then pure child else specializeType bindings child
    throughRef := false
  return parent

def RecordShapes.project (shapes : RecordShapes) (ty : String) (path : List String) : Except String String :=
  shapes.projectWith (fun _ _ => none) ty path

def descriptorField (name : String) : Bool :=
  name == "len" || name == "capacity" || name == "tag"

/-- Check the payload declaration before inserting its checked element projection. -/
def RecordShapes.payload? (shapes : RecordShapes) (ty : String) (access : MemberAccess) : Option String := do
  let ("cell",elem) ← shapes.indexed? ty | none
  match access with
  | .field field =>
    guard (!descriptorField field)
    guard ((← shapes.referent? elem).visible.lookup? field).isSome
  | .window =>
    let (kind,_) ← shapes.indexed? elem
    guard (kind == "array" || kind == "buffer")
  return elem

/-- A descriptor property reads the enclosing place. A product field
    with the same spelling is an ordinary projection. -/
def RecordShapes.residentField? (shapes : RecordShapes) (ty : String) (path : List String)
    (layout : String → Bool := fun _ => false) : Except String (Option String) :=
  match shapes.project ty path with
  | .ok field => .ok (some field)
  | .error msg =>
    if path.getLast?.any (fun name => descriptorField name || (EncodingPart.ofName? name).isSome || layout name) then .ok none
    else .error msg

def RecordShapes.variant? (shapes : RecordShapes) (ty : String) : Option (String × Bool) := do
  let app ← (shapes.application ((ty.splitOn "@").head!)).toOption
  let shared := app.1 == "ref"
  let value := if shared then app.2.head! else ty
  let shape ← shapes.lookup? (← (shapes.dereference app).toOption).1
  guard (!shape.alternatives.isEmpty)
  return (value,shared)

/-- An opened nested position retains the same root as its enclosing case.
    A plain reference instead gets its origin from the checked match edge. -/
def RecordShapes.caseType (shapes : RecordShapes) (value : String) (shared : Bool) (field : String) : String := Id.run do
  if shared then return "ref<" ++ field ++ ">"
  if let [_,root] := value.splitOn "@" then
    let key := (field.splitOn "<").head!
    if (shapes.lookup? key).any (·.anchored) then return field ++ "@" ++ root
  return field

end Vive.Surface.Frame
