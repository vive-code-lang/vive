-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Callable
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.Family.Private
import Vive.Core.IR.Lanes
import Vive.Core.TypeGrowth.Variables
import Vive.Core.Requirements.Structural
import Vive.Core.Check.CallAccess
import Vive.Source.Word
import Vive.Surface.Frame.TypeNames
import Vive.Surface.Syntax.Cursor
import Vive.Source.RecordSyntax
import Vive.Source.StorageOps
import Vive.Source.Visibility
import Vive.Source.Reachable
import Vive.Std.Manifest

namespace Vive.Surface.Frame

/-- An interface needs its first member at each visible qualifier. A
    provider contributes each explicitly bound operation under its local name. -/
inductive MemberKey where
  | protocol (name : String)
  | provider (method : String)
  deriving BEq, Hashable

private abbrev Names := List (String × String)

structure MemberGroup where
  names : Names := []
  select? : Thunk (Option (Core.Ty → Names)) := Thunk.pure none

abbrev MemberNames := Std.HashMap MemberKey MemberGroup

def MemberNames.addProvider (ns : MemberNames) (method name origin : String) : MemberNames :=
  let key := MemberKey.provider method
  ns.insert key {names := (name,origin) :: (ns.getD key {}).names}

def MemberNames.add (ns : MemberNames) (name : String) (c : Callable) : MemberNames := Id.run do
  if let some method := c.frame.providerMethod? then
    return ns.addProvider method name (c.modulePath.getD "")
  let some id := c.frame.member | return ns
  if id.siblings.head? != some id.name then return ns
  let stem := name.dropRight (id.name.length + 1)
  let key := MemberKey.protocol id.protocol
  return ns.insert key {names := (stem,id.name) :: (ns.getD key {}).names}

/-- Scope updates share the package lookups. A function field
    directly on the scope can capture the previous scope on each update. -/
structure PackageResolver where
  resolve : String → Option Callable
  hidden : String → Option Source.Line
  members : Thunk MemberNames
  qualifier : String → Bool
  symbol? : String → Option String

/-- Exact names can use the import closure. Namespace shorthand follows
    only public edges after the first import. -/
structure FileScope where
  reachable : Thunk (Std.HashSet String)
  imports : List String
  publicImports : Thunk Source.PublicImports
  packageCalls : Bool
  packageTypes : Std.HashMap String (List Source.Line)

/-- Each file has its own declarations, with one immutable index of the public
    procedures in its compilation unit. A package resolves interface names
    through its lexical import map. A private declaration shadows both. -/
structure Callables where
  emptyOwners : Std.HashSet String := {}
  /-- Plain products this file can fill directly. An importing peer
      may have access to fewer of their nested fields. -/
  localFills : List String := []
  grants : Std.HashMap String (List (String × Callable)) := {}
  peerCalls : Std.HashMap String (Option Callable) := {}
  own : Std.HashMap String Callable := {}
  shared : Std.HashMap String Callable := {}
  bindings : Std.HashSet String := {}
  fileScope : Option FileScope := none
  directImports : Std.HashSet String := {}
  hidden : Std.HashMap String Source.Line := {}
  nominals : TypeNames := {}
  localTargets : Source.Targets.Local := {}
  typeOrigins : Std.HashMap String (List Source.Line) := {}
  package : Option PackageResolver := none
  members : MemberNames := {}
  associated : Associations := {}
  packetKeys : Std.HashSet String := {}
  packets : Std.HashMap String Core.PackedFields := {}
  aliases : List Source.Line := []
  aliasScope : Option (Thunk (Except String Core.TypeScope)) := none
  parameters : List String := []
  deriving Inhabited

partial def needsTypeArgument (params : List String) (ty : String) : Bool := Id.run do
  if params.isEmpty then return false
  let .ok (name,args) := Core.typeApplication ty | return false
  return params.contains name || args.any (needsTypeArgument params)

/-- A parameter from the enclosing call can constrain a produced value
    only when its type is known in the caller's scope. -/
def Callable.inputHint (c : Callable) (f : Source.Formal) : Option String :=
  if c.typeParams.isEmpty then f.type
  else f.type.filter fun ty => !needsTypeArgument c.typeParams (ty.splitOn "@").head!

/-- A positional call reads named inputs once computed operands have
    finished. A wider slot can receive every value of the input type.
    Edits, transfers and both exits keep their original places. -/
@[inline] def Callable.widenInput {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (f : Source.Formal) (x : String) (typeOf : String → m (Option String))
    (promote : String → String → Core.IntDomain → m String) : m String := do
  unless c.mode f == .read || c.mode f == .value do return x
  let some ty := c.inputHint f | return x
  let .wider domain := shapes.integerFit (← typeOf x) (some ty) | return x
  promote x ty domain

def Callable.widenInputs {m : Type → Type} [Monad m] (c : Callable) (shapes : RecordShapes)
    (args : List String) (typeOf : String → m (Option String))
    (promote : String → String → Core.IntDomain → m String) : m (List String) := do
  let fs := c.frame.formals
  if fs.length != args.length || c.frame.entry.length != fs.length then return args
  (fs.zip args).mapM fun (f,x) => c.widenInput shapes f x typeOf promote

/-- Types are keyed by physical place. Resolve a source name just once,
    before projecting fields of its declared record. -/
def RecordShapes.placeType? (shapes : RecordShapes) (types : Std.HashMap String String)
    (name : String) : Option String := do
  if let some ty := types[name]? then return ty
  if name.front == '"' then return "bytes"
  guard (name.contains '.')
  let root :: fields := name.splitOn "." | none
  (shapes.project (← types[root]?) fields).toOption

/-- A lexical name for an indexed item carries the type of the item,
    while its stored root keeps the collection type. -/
def RecordShapes.indexedAliasType? (shapes : RecordShapes) (aliases : NamedPlaces)
    (name : String) : Option String := do
  guard (!aliases.isEmpty)
  let root :: fields := name.splitOn "." | none
  let path ← aliases[root]?
  guard (!path.items.isEmpty)
  (shapes.project path.ty fields).toOption

/-- A cut, possibly followed by selections, computes a new receiver. -/
def clipped : Expr → Bool
  | .window .. => true
  | .field base _ => clipped base
  | _ => false

/-- A computed operand can initialize a fresh place. Borrow, edit and move
    expressions identify existing storage and retain their explicit modes. -/
def computedInput : Expr → Bool
  | .literal .. | .boolean .. | .binary .. | .index .. | .call .. => true
  | .name t => t.isDecimal
  | .unary op _ => !["move","edit","&"].contains op.text
  | .field root _ | .propagate _ root => computedInput root
  | _ => false

/-- Only a source literal itself receives the precision of a float context.
    Arithmetic on integer operands stays in its original domain. -/
def decimalAtom? : Expr → Option Token
  | .name t | .literal t _
  | .unary { text := "-", .. } (.name t) | .unary { text := "-", .. } (.literal t _) =>
    if t.isBase10 then some t else none
  | _ => none

/-- A bare integer literal can use a domain fixed by another
    operand or the destination. An expression keeps its own domain. -/
def integerAtom : Expr → Bool
  | .literal .. | .unary { text := "-", .. } (.literal ..) => true
  | _ => false

def RecordShapes.inputType (shapes : RecordShapes) (e : Expr) (f : Source.Formal) (hint : Option String) : String :=
  let contextual := integerAtom e || (e matches .call {text := "if word", ..} _)
  ((if contextual then hint.filter shapes.fixedInteger else none) <|> f.type).getD "word"

def Callable.needsContext (c : Callable) (f : Source.Formal) : Expr → Bool
  | .call .. | .unary {text := "..", ..} (.literal _ 0) => true
  | .propagate _ e => c.needsContext f e
  | e => integerAtom e || (computedInput e && c.mode f == .take) ||
    ((decimalAtom? e).isSome && (c.inputHint f).all (fun ty => ty == "f32" || ty == "f64"))

/-- Observe the declared type, never the subscript or the contents. -/
private def placeEvidence (shapes : RecordShapes) (lookup : String → Option String) :
    Expr → Option String
  | .name t => lookup t.text
  | .field base f => do (shapes.project (← placeEvidence shapes lookup base) [f.text]).toOption
  | .index base .. => do return (← shapes.indexed? (← placeEvidence shapes lookup base)).2
  | .unary op e => do
    let ty ← placeEvidence shapes lookup e
    if op.text == "edit" || op.text == "move" then return ty
    guard (op.text == "&")
    let ty := (ty.splitOn "@").head!
    return if ty.startsWith "ref<" then ty else "ref<" ++ ty ++ ">"
  | _ => none

def RecordShapes.shapeOf? (shapes : RecordShapes) (lookup : String → Option String)
    (place : Expr) : Option RecordShape := do
  shapes.referent? (← placeEvidence shapes lookup place)

/-- All tokens are already in the procedure inventory. Look up the
    selected spellings before installing a typed resolver. -/
def RecordShapes.usesSelectors (shapes : RecordShapes) (names : Std.HashSet String) : Bool :=
  let keys := shapes.selectedNames
  if names.contains "[" then true
  else if keys.isEmpty then false
  else if keys.size ≤ names.size then keys.any names.contains else names.any keys.contains

/-- Lexical bindings shadow procedure-wide slots. Ordinary implicit places
    already have their physical spelling. -/
def boundPlace? (lexical procedure : Std.HashMap String String) (key : String) : Option String :=
  lexical[key]? <|> if privateName key then procedure[key]? else none

namespace Callables

/-- A client can name an opaque type returned by an imported function even
    when the producer keeps its representation private. -/
def withType (s : Callables) (d : Source.Declaration) : Callables := Id.run do
  let s := match d.emptyValue? with
    | none => s
    | some (raw,fields) =>
      let name := (TypeNames.declared? d).getD ((raw.splitOn "<").head!)
      let localFills := match Source.recordModifiers d.words with
        | (_,_, "record" :: _ :: members) =>
          if fields.isEmpty && (Source.recordMembers members).disposer.isNone then name :: s.localFills else s.localFills
        | _ => s.localFills
      {s with emptyOwners := s.emptyOwners.insert name, localFills}
  let some name := TypeNames.declared? d | return s
  let origins := s.typeOrigins.getD name []
  -- Sibling binary imports may carry the same transitive type header.
  if origins.any (fun h => h.file == d.header.file && h.number == d.header.number && h.words == d.words) then return s
  let typeOrigins := s.typeOrigins.insert name (d.header :: origins)
  let aliases := if d.words.head? == some "type" then d.header :: s.aliases else s.aliases
  return {s with aliases,typeOrigins}

def knowsType (s : Callables) (name : String) : Bool :=
  match s.fileScope with
  | none => s.typeOrigins.contains name
  | some scope =>
    scope.packageTypes.contains name ||
      (s.typeOrigins.getD name []).any fun h => scope.reachable.get.contains (h.file.getD "<source>")

/-- All callers share this scope. An ordinary structural match needs no
    alias table and keeps the author's spelling in the inferred place. -/
def bindAliases (s : Callables) : Callables :=
  if s.aliases.isEmpty then s else
  let definitions := s.aliases
  let scope := Thunk.mk fun _ => do
    let aliases ← definitions.mapM fun l => Core.parseAlias l.location l.words
    Core.TypeScope.ofAliases aliases
  definitions.foldl (fun out d => Id.run do
    let "type" :: name :: "packed" :: cells := d.words | return out
    let .ok (id,fields) := Core.packedDeclaration name cells | return out
    let keys := fields.fold (fun keys key _ => keys.insert key) out.packetKeys
    return {out with packetKeys := keys, packets := out.packets.insert id.val fields})
    {s with aliasScope := some scope}

def packetField? (s : Callables) (fmt : Core.PackedFormat) (key : String) : Option Core.PackedField := do
  let .packet id := fmt | none
  let fields ← s.packets[id.val]?
  fields[key]?

def enter (s : Callables) (name : String) : Callables := Id.run do
  if !name.contains '<' then return s
  let .ok proc := Core.declaredProc name | return s
  let nominals := proc.params.foldl (fun ns n => ns.erase n) s.nominals
  return {s with nominals,parameters := proc.params}

def inferStorage (s : Callables) (c : Callable) (evidence : Array (Source.Formal × String)) :
    Except String Callable := do
  let matched ← c.inferStorage evidence s.associated (unresolved := s.aliasScope)
  if matched.typeParams.isEmpty then return matched
  let some scope := s.aliasScope | return matched
  c.inferStorage evidence s.associated (← scope.get) s.parameters

/-- A sibling place or destination can fix the type of a nested producer.
    Match once for the call. Final admission still uses the evaluated inputs. -/
def nestedHints (s : Callables) (c : Callable) (args : List Expr)
    (shapes : RecordShapes) (lookup : String → Option String)
    (results : List (Option String)) : Std.HashMap String String := Id.run do
  let inputs := c.inputs.zip args
  unless inputs.any (fun (f,e) => c.needsContext f e && (c.inputHint f).isNone) do return {}
  let mut known := #[]
  for (f,e) in inputs do
    if let some ty := placeEvidence shapes lookup e then known := known.push (f,ty)
  for (f,ty?) in c.successResults.zip results do
    if let some ty := ty? then known := known.push (f,ty)
  if known.isEmpty then return {}
  let .ok instance_ := s.inferStorage c known | return {}
  let mut hints := {}
  for (f,e) in instance_.inputs.zip args do
    if instance_.needsContext f e then
      if let some ty := instance_.inputHint f then hints := hints.insert f.name ty
  return hints

def inferExpression (s : Callables) (c : Callable) (evidence : Array (Source.Formal × String))
    (expected : Option String) : Except String Callable := do
  -- A nested call has no destination yet. Supply the consuming parameter's
  -- type as the last piece of evidence without creating a temporary.
  let mut evidence := evidence
  if let some ty := expected then
    if let [f] := c.successResults then evidence := evidence.push (f,ty)
  let resolved ← s.inferStorage c evidence
  unless resolved.typeParams.isEmpty do
    for f in resolved.frame.formals do
      let ty := (f.type <|> resolved.frame.resultType f.name).getD "word"
      if !f.live && needsTypeArgument resolved.typeParams (ty.splitOn "@").head! then
        throw s!"cannot infer the type of '{f.name}'. Declare the result type or supply type arguments"
  return resolved

private def typeScope (s : Callables) : Core.TypeScope :=
  (s.aliasScope.bind fun f => f.get.toOption).getD {}

def storageType? (s : Callables) (ty : String) : Option Core.Ty :=
  (s.typeScope.resolve s.parameters (ty.splitOn "@").head!).toOption

def zeroFactory (name : String) := "__vive_empty_" ++ name

/-- Resolve aliases through the same nominal inventory used by method lookup. -/
def emptyConstructor? (calls : Callables) (ty : String) : Except String (Option String) := do
  if calls.emptyOwners.isEmpty then return none
  let some t@(.named name _) := calls.storageType? ty | return none
  unless calls.emptyOwners.contains name do return none
  let ctor := zeroFactory name
  if calls.own[ctor]?.any (fun c => c.origin.words.head? == some "private") then
    throw s!"private procedure '{ctor}' conflicts with the declared empty constructor of '{name}'"
  return some (zeroFactory t.spelling)

/-- Structural uses can inspect a nominal declaration even when this file
    has no permission to project its fields. -/
private def canUse (calls : Callables) (shapes : RecordShapes)
    (permitted : RecordShape → Bool) (ty : Core.Ty) : Bool :=
  ty.isScalar || (ty.useFields fun name args => do
    let shape ← shapes.lookup? name <|> (calls.typeOrigins.getD name []).findSome? fun header =>
      (({} : RecordShapes).add header.words).lookup? name
    guard (permitted shape)
    let bindings := shape.parameters.zip args
    (← shape.payloadTypes.get).mapM fun (field,t) => do
      return {name := field, ty := ← (calls.typeScope.resolveExpr bindings t).toOption}) == some []

def zeroLayout (calls : Callables) (shapes : RecordShapes) (ty : String) : Except String ZeroShape :=
  shapes.zeroShape ty calls.emptyConstructor? fun element =>
    (calls.storageType? element).any (calls.canUse shapes fun r => r.duplicate && r.forget)

def canForget (calls : Callables) (shapes : RecordShapes) (ty : String) : Bool :=
  (calls.storageType? ty).any (calls.canUse shapes RecordShape.forget)

/-- A backedge can revisit a fresh scalar place or an unbound, forgettable
    value. Core checks that all loans have ended before the clear. -/
def clearOnReentry (calls : Callables) (shapes : RecordShapes) (ty : String)
    (floatParam : Option String) (singleVisit scratch : Bool) : Bool :=
  !singleVisit && (shapes.isScalar ty floatParam ||
    (scratch && !ty.contains '@' && calls.canForget shapes ty))

/-- Only a wildcard needs the child's header. Share the same type
    scope used for storage and preserve the declaration's parameter names. -/
def childNames (calls : Callables) (locals : Callables := {}) : ChildNames :=
  let own := locals.typeOrigins
  let shared := calls.typeOrigins
  let aliases := calls.aliasScope
  fun params ty => Id.run do
    let scope := (aliases.bind fun f => f.get.toOption).getD {}
    let .ok (.named name _) := scope.resolve params ty | return []
    let some (h :: _) := own[name]? <|> shared[name]? | return []
    return productNames h.words

/-- Reinterpretation first forgets the old layout through a raw byte
    reborrow. The following window has the requested layout. -/
def rawBridge? (s : Callables) (parent : Option String) (dst : Core.Ty) : Option Core.Ty := do
  guard dst.packedFormat?.isSome
  let source ← s.storageType? (← parent)
  guard (source.packedFormat?.isSome && !dst.acceptsByteWindow source)
  return dst.byteCarrier

def namedLayout? (s : Callables) (label : String) : Option Core.PackedFormat := do
  if s.aliases.isEmpty then none else
  let name := s.nominals.getD label label
  guard (s.knowsType name)
  (← s.storageType? name).packedFormat?

/-- A fixed member denotes a value. A stream or layout selector
    denotes a view and takes its entire extent from the receiver. -/
inductive ByteSelection where
  | member (field : Core.PackedField)
  | layout (format : Option Core.PackedFormat)

def ByteSelection.view? (edit : Bool) : ByteSelection → Option Core.Ty
  | .member f => if f.offset.isNone then some (.packedBytes edit f.format) else none
  | .layout fmt => some (.bytesOf edit fmt)

def octetView (ty : Core.Ty) : Bool :=
  ty.isByteView || (ty matches .view _ .octet)

def byteStorage (ty : Core.Ty) : Bool :=
  octetView ty || ty.sliceElement? == some .octet

def octetSequence (ty : Core.Ty) : Bool :=
  !ty.isByteView && byteStorage ty

/-- A compaction cursor exposes its live interval through a slice. -/
def needsSlice (src dst : Option Core.Ty) : Bool :=
  dst.any (fun ty => ty.isByteView && !ty.isExclusiveView) &&
    src.any (·.referent == .compact .octet)

def projectedWindow (ty : Option Core.Ty) (op := "bytes.window") : String :=
  if op == "bytes.window" && ty.any octetSequence then "view.open" else op

/-- A packed access on a descriptor is direct. Other owners lend
    their whole contiguous extent for the duration of this access. -/
def directPacked (ty : Core.Ty) : Bool :=
  ty.isByteView || ty == .slice .octet

def packedCarrier (ty : Core.Ty) (editing : Bool) : String × String :=
  if editing then ("mutbytes","bytes.write")
  else if octetView ty then ("bytes","bytes.read")
  else ("slice<u8>","slice.read")

def lengthOp (read_ : String) := if read_ == "slice.read" then "slice.len" else "bytes.len"

def layoutKey (s : Callables) (key : String) : Bool :=
  key.startsWith "bytes<" || s.packetKeys.contains key || (!s.aliases.isEmpty && s.typeOrigins.contains (s.nominals.getD key key))

def byteSelection? (s : Callables) (ty : Core.Ty) (name : String) : Option ByteSelection := do
  -- The resolved member on a selected cell carries its canonical view type.
  if name.startsWith "bytes<" && byteStorage ty then
    return .member ⟨← (← s.storageType? name).packedFormat?,none⟩
  if let some fmt := ty.packedFormat? then
    if name == "bytes" then return .layout none
    if fmt.isPacket then return .member (← s.packetField? fmt name)
  guard (byteStorage ty)
  if let some fmt := Core.PackedFormat.scalar? name then return .layout (some fmt)
  let fmt ← s.namedLayout? name
  if fmt.isPacket then return .layout (some fmt)
  return .member ⟨fmt,none⟩

private def byteName (s : Callables) (key : String) :=
  key == "bytes" || (Core.PackedFormat.scalar? key).isSome || s.layoutKey key

def byteProperty (s : Callables) (field : String) :=
  field == "stride" || s.byteName field

/-- Selectors preserve the extent. Each cut becomes the receiver of
    the following selector, with bounds in the preceding layout's units.
    The client supplies lexical types. No coordinates are evaluated here. -/
def byteReceiver? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty)) :
    Expr → m (Option (Expr × Core.Ty))
  | e@(.window parent ..) => do
    return (← s.byteReceiver? declared parent).map fun (_,ty) => (e,ty)
  | e@(.call {text := "if word", ..} ⟨[_,yes,no]⟩) => do
    let some (_,a) ← s.byteReceiver? declared yes | return none
    let some (_,b) ← s.byteReceiver? declared no | return none
    if (a.isByteView || b.isByteView) && a.packedFormat? == b.packedFormat? then
      return some (e,Core.Ty.bytesOf false a.packedFormat?)
    return none
  | e@(.field parent key) => do
    if s.byteName key.text then
      if let some (root,ty) ← s.byteReceiver? declared parent then
        let role := s.byteSelection? ty key.text
        return (role.bind (ByteSelection.view? false)).map (root,·)
    return ((← declared e).filter byteStorage).map (e,·)
  | e => do return ((← declared e).filter byteStorage).map (e,·)

private def sliceChoice? {m} [Monad m] (declared : Expr → m (Option Core.Ty)) :
    Expr → m (Option Core.Ty)
  | .call {text := "if word", ..} ⟨[_,yes,no]⟩ => do
    let some elem ← sliceChoice? declared yes | return none
    return if (← sliceChoice? declared no) == some elem then some elem else none
  | .window place .. => do return (← declared place).bind Core.Ty.sliceElement?
  | e@(.name _) => do
    let some (.slice elem) ← declared e | return none
    return some elem
  | _ => pure none

/-- The selected arm produces one descriptor. Check only the place types
    here, leaving both sets of bounds in their respective branches. -/
def heldDescriptor? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (e : Expr) : m (Option Core.Ty) := do
  unless e matches .index .. | .call {text := "if word", ..} _ do return none
  if let some (_,ty) ← s.byteReceiver? declared e then
    if ty.byteCarrier == .bytes then return some ty
  return (← sliceChoice? declared e).map Core.Ty.slice

/-- Resolve a packed traversal to the underlying byte storage and its
    selected cell type. This only describes a place, without reading it. -/
def cellPlace? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (src : Expr) : m (Option (Expr × Core.PackedFormat)) := do
  let .field base key := src | return none
  let some fmt := Core.PackedFormat.scalar? key.text | return none
  let some (root,_) ← s.byteReceiver? declared base | return none
  return some (root,fmt)

def byteField? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (base : Expr) (name : String) (hint : Option String := none) : m (Option (Expr × ByteSelection)) := do
  unless s.byteName name do return none
  let source := hint.bind s.storageType?
  let some (root,ty) ← source.elim (s.byteReceiver? declared base) (fun ty => pure (some (base,ty))) | return none
  return (s.byteSelection? ty name).map (root,·)

/-- A bare reference names its referent. The new loan retains the
    original reference just like a projection with a nonempty path. -/
def reborrows (calls : Callables) (ty : String) : Bool :=
  calls.storageType? ty matches some (.ref _)

/-- Structural equality visits only complete products visible at the comparison site. -/
private def nominalType? (calls : Callables) (ty : String) : Option Core.Ty := do
  if ty == "word" then none else
    let t := (← calls.storageType? ty).referent
    if t matches .named .. then some t else none

def comparableProduct? (calls : Callables) (shapes : RecordShapes) (ty : String) :
    Option Core.Ty := do
  let nominal ← nominalType? calls ty
  let _ ← (← shapes.referent? ty).product
  return nominal

def productFields (calls : Callables) (shapes : RecordShapes) (ty : String) :=
  shapes.comparisonLeaves ty (fun field => (nominalType? calls field).isSome)

/-- The storage shape selects the borrowing operation for sequence equality. -/
def comparableSequence? (s : Callables) (ty : String) : Option Core.Ty := do
  if ty == "word" then none else
    let t ← s.storageType? ty
    match t with
    | .bytes | .mutbytes | .slice _ | .array .. | .ref (.array ..) | .view .. => return t.referent
    | _ => none

private def octets : Core.Ty → Bool
  | .bytes | .mutbytes | .array _ .octet | .slice .octet | .view _ .octet => true
  | _ => false

/-- A byte projection must preserve the meaning of equality. In particular the
    two windows must have the same integer domain before we erase their types. -/
def comparisonOp? (left right : Core.Ty) : Option String :=
  let mixed := if octets left && octets right then some "bytes.equal" else none
  match left, right with
  | .view _ a, .view _ b =>
    if a == b && left.isIntegerView then some "bytes.equal" else none
  | .view .., _ | _, .view .. => mixed
  | _, _ =>
    if left.isByteView != right.isByteView then mixed
    else some (if left.isByteView then "bytes.equal" else "slice.equal")

/-- A mixed octet comparison borrows the full row until the predicate
    consumes it. Its element count is already measured in bytes. -/
def comparisonView? (op : String) (ty : Core.Ty) : Option (String × String) :=
  if op != "bytes.equal" then none else
    match ty with
    | .view .. => some ("view.int_bytes", "view.len")
    | .slice .octet => some ("view.open", "slice.len")
    | .array _ .octet => some ("view.open", "array.len")
    | _ => none

/-- The parent determines the element and unit of the bounds. A fresh
    window is shared. Core checks any explicitly requested edit. -/
def window? (s : Callables) (parent : String) (edit : Bool) (dest : Option String := none) :
    Option (String × String) := do
  let target := dest.bind s.storageType?
  guard (!edit || target.all Core.Ty.isExclusiveView)
  let writable := edit || target.any Core.Ty.isExclusiveView
  let view := fun elem => ("view.open",(Core.Ty.view writable elem).spelling)
  match ← s.storageType? parent with
  | .bytes | .mutbytes => return ("bytes.window", if writable then "mutbytes" else "bytes")
  | .packedBytes _ layout => return ("bytes.window",(Core.Ty.packedBytes writable layout).spelling)
  | .view _ elem => return view elem
  | .owner | .ref .owner | .span =>
    guard (!writable)
    return ("span.open","span")
  | t =>
    let elem ← t.sliceElement?
    if edit || target.any Core.Ty.isTypedView || (elem == .octet && target.any Core.Ty.isByteView) then return view elem
    return ("slice.open",(Core.Ty.slice elem).spelling)

def fullWindow (arg : Expr) : Expr :=
  .window arg arg.site (.literalAt arg.site 0) (.name (arg.site.token ".."))

/-- A complete stored row in a byte table is a shared window. -/
def byteRow (e : Expr) (ty : Option Core.Ty) : Expr :=
  match ty.map Core.Ty.referent with
  | some (.cell item) => if octetSequence item then fullWindow (.index e e.site (.literalAt e.site 0)) else e
  | some item => if octetSequence item then fullWindow e else e
  | none => e

/-- The selected descriptor has one common opening after either arm.
    An argument keeps this loan while later operands run. -/
def selectedWindow? (e : Expr) : Option Expr :=
  if e matches .call {text := "if word", ..} _ then some (fullWindow e) else none

/-- Surface signatures store T[] as slice<T>. Only an alias can hide a
    shared slice behind another constructor. -/
private def sliceInput (s : Callables) (ty : String) : Bool := Id.run do
  if ty.startsWith "slice<" then return true
  if ty == "word" || s.aliases.isEmpty then return false
  let some scope := s.aliasScope.bind (·.get.toOption) | return false
  let head := ty.takeWhile fun c => c != '<' && c != '@'
  return (scope.alias? head).isSome && (s.storageType? ty matches some (.slice _))

structure BufferWindows where
  slice : String → Bool := fun _ => false
  buffer : Expr → Bool := fun _ => false

def bufferWindows (s : Callables) (shapes : RecordShapes) (lookup : String → Option String) : BufferWindows :=
  ⟨s.sliceInput, fun e =>
    ((placeEvidence shapes lookup e).bind s.storageType?).any fun ty => ty.referent matches .buf _⟩

/-- Assigning a shared descriptor borrows its full range. -/
def wholeRead? (s : Callables) (ty : String) : Option (String × String) :=
  if ty == "word" then none else
    match s.storageType? ty with
    | some .bytes => some ("bytes.len","bytes.window")
    | some (.slice _) => some ("slice.len","slice.open")
    | _ => none

/-- A bare or explicitly shared buffer place supplies its initialized
    elements. Work through the ordinary window so its length is read here. -/
def BufferWindows.cut? (windows : BufferWindows) (formal : Option String) (arg : Expr) : Option Expr := do
  guard (formal.any windows.slice)
  let src := match arg with | .unary {text := "&", ..} place => place | _ => arg
  guard (src matches .name .. | .field .. | .index ..)
  guard (windows.buffer src)
  return fullWindow src

structure ViewReads where
  first : Std.HashMap String Source.Formal := {}
  windows : Array (Nat × String × String) := #[]

/-- Reopen whole typed descriptors only at repeated shared positions.
    Resolve aliases and the caller's element type only on a repeat. -/
def ViewReads.add (reads : ViewReads) (s : Callables) (c : Callable) (f : Source.Formal)
    (types : Std.HashMap String String) (src : String) (pos : Nat) : ViewReads := Id.run do
  let formal := f.type.getD "word"
  if formal == "word" || formal == "bytes" then return reads
  let some prior := reads.first[src]? | return {reads with first := reads.first.insert src f}
  let some (.view _ elem) := types[src]?.bind s.storageType? | return reads
  let shared := fun x => c.mode x == .read && (x.type.bind s.storageType? matches some (.view false _))
  unless shared prior && shared f do return reads
  return {reads with windows := reads.windows.push (pos,f.name,(Core.Ty.view false elem).spelling)}

/-- Keep these arguments as places. Core checks the layout and access mode. -/
def viewStorage (s : Callables) (ty : String) : Bool :=
  (s.storageType? ty).any fun t => t.referent matches .named .. | .array .. | .buf _

/-- Only equal storage can receive a result without conversion. Compare
    anchored types by their full spelling to retain the borrow origin. -/
def inlineResult (s : Callables) (ty dst : String) : Bool :=
  ty == dst || (!ty.contains '@' && !dst.contains '@' &&
    (s.storageType? ty).any fun t => s.storageType? dst == some t)

/-- Repeated destinations need ordered publication. Index vacancies once
    for a tuple, as its bindings may be introduced on either side of the
    argument evaluation. -/
def freshResults (targets before after : List String) : String → Bool :=
  if !Vive.allDistinct targets then fun _ => false
  else if targets.length ≤ 1 then fun n => before.contains n || after.contains n
  else (Std.HashSet.ofList (before ++ after)).contains

structure ResultPlace where
  ty : String
  direct : Bool

/-- A loan is installed directly by a call edge. Its local has no formal
    origin. A scoped product instead keeps its anchors in the caller's names. -/
def resultPlace (s : Callables) (ty : String) (actual : String → String := id) : ResultPlace :=
  if !ty.contains '@' then ⟨ty, (Core.TypeExpr.builtinAtom ty <|> s.storageType? ty).any Core.Ty.isLoanResult⟩
  else if (s.storageType? ty).any Core.Ty.isLoan then ⟨(ty.splitOn "@").head!, true⟩
  else ⟨reanchor ty actual, false⟩

private def namespaceImport (s : Callables) (path : String) : Bool :=
  s.directImports.contains path || s.fileScope.any fun scope =>
    !scope.imports.isEmpty && scope.publicImports.get.reexports scope.imports path

private def visible (s : Callables) (c : Callable) : Bool :=
  match s.fileScope, c.modulePath with
  | some scope, some path => scope.packageCalls || s.namespaceImport path || scope.reachable.get.contains path
  | _, _ => true

def missingImport? (s : Callables) (name : String) : Option String := do
  if s.own.contains name || s.package.isSome then none else
    let c ← s.shared[name]?
    if s.bindings.contains name || s.visible c then none else
      some s!"procedure '{name}' requires import of {← c.modulePath}"

def localTarget? (s : Callables) (name : String) : Option String := do
  if s.localTargets.selected.isEmpty then none else
    let stem := (name.splitOn "<").head!
    let target ← s.localTargets.selected[stem]?
    return target ++ name.drop stem.length

private def fromPeer? (s : Callables) (name : String) := (s.peerCalls[name]?).join

def find? (s : Callables) (name : String) : Option Callable :=
  let own := s.own[name]?
  match s.package with
  | none => own <|> s.shared[name]?.filter (fun c => s.bindings.contains name || s.visible c) <|> s.fromPeer? name
  | some pkg =>
    if own.any (fun c => c.origin.words.head? == some "private") then own
    else pkg.resolve name <|> own <|> s.shared[name]? <|> s.fromPeer? name

/-- A namespace abbreviates declarations in the author's lexical scope.
    Linking another caller cannot change the expansion of a short name. -/
def lexical (s : Callables) (name : String) :=
  s.own.contains name || s.package.any (fun pkg => (pkg.resolve name).isSome) ||
    (s.shared[name]? <|> s.fromPeer? name).any (fun c => c.modulePath.any s.namespaceImport)

def contains (s : Callables) (name : String) := (s.find? name).isSome

def wordBuiltin (name : String) :=
  ["min","max","clz","ctz","sext","sar","mulhi"].contains name || (Core.IR.LaneOp.parse? name).isSome

/-- A bare instruction stays an instruction when a procedure family is
    opened. Explicit selectors keep their ordinary lexical priority. -/
private def intrinsic (stem : String) :=
  Core.reservedTypeName stem || wordBuiltin stem || (Source.LayoutQuery.fromCall? stem).isSome ||
    (Core.IR.Bin.common? stem).isSome || (Core.IR.Cmp.parse? stem).isSome ||
    ["Word","static","maskof","nameof","set","divmod","alloc","grow","release","len","capacity","load","store",
     "field","get","clear","dup","move","drop","pack","unpack","case","inject","call","branch","jump","fault","return"].contains stem

/-- One visible procedure can abbreviate a call. Observe missing candidates so
    adding a declaration invalidates the same short spelling on reload. -/
def prefixTarget (s : Callables) (shapes : RecordShapes) (sig : Source.Signature)
    (name : String) : Except String (String × List String) := do
  if s.localTargets.prefixes.isEmpty then return (name,[])
  let stem := Source.Targets.name name
  if !Surface.validName stem || s.contains stem || intrinsic stem || sig.formals.any (·.name == stem) ||
      s.parameters.contains stem || (shapes.lookup? (s.nominals.resolve stem)).isSome then return (name,[])
  let candidates := s.localTargets.prefixes.map (· ++ stem)
  let (visible,missing) := candidates.partition s.contains
  match visible with
  | [] => return (name,missing)
  | [n] => return (n ++ name.drop stem.length,stem :: missing)
  | a :: b :: _ => throw s!"ambiguous procedure '{stem}' from '{a}' and '{b}'. Use its full name"

def get! (s : Callables) (name : String) := (s.find? name).get!
def hidden? (s : Callables) (name : String) := (s.package.bind fun pkg => pkg.hidden name) <|> s.hidden[name]?

def privateReason? (s : Callables) (name : String) : Option String := do
  let stem := (name.splitOn "<").head!
  if (s.peerCalls[stem]?).any Option.isNone && !s.contains stem then return Source.ambiguousPeerMessage stem
  if let some reason := s.missingImport? stem then return reason
  let origin ← s.hidden? stem
  if s.contains stem then none else
    let location := s!"{origin.file.getD "<source>"}:{origin.number}:{origin.column}"
    if origin.words.head? == some "extern" then
      some (Source.privateMemberMessage "procedure" stem location
        s!"Use 'pub extern {origin.words[1]!}' to export the binding or expose a public wrapper in the declaring module.")
    else some (Source.privateMemberMessage "procedure" stem location)

def memberTarget? (s : Callables) (name : String) : Option String := do
  if name.contains '.' then
    let stem := (name.splitOn "<").head!
    let parts := stem.splitOn "."
    let member := parts.getLast!
    let flat := String.intercalate "." parts.dropLast ++ "_" ++ member
    if (s.find? flat).any (fun c => c.frame.member.any (·.name == member)) then
      return flat ++ name.drop stem.length
  none

private def spellings (s : Callables) (key : MemberKey) (receiver : Option Core.Ty := none) : Names :=
  let names (group : MemberGroup) := match receiver,group.select?.get with
    | some ty,some index => index ty
    | _,_ => group.names
  names (s.members.getD key {}) ++ (s.package.map (fun p => names (p.members.get.getD key {}))).getD []

def firstMember? (s : Callables) (protocol : String) : Option Callable :=
  (s.spellings (.protocol (protocol.splitOn ".").getLast!)).findSome? fun (label,first) => do
    guard (label == protocol)
    let c ← s.find? (label ++ "_" ++ first)
    guard (c.frame.member.any (·.name == first))
    return c

/-- Look up a method among the receiver's implementations, through the
    caller's imports. Aliases of the same declaration count once. -/
def boundMember? (s : Callables) (ty method : String) (receiver : Core.Ty) : Except String (Option String) := do
  if s.associated.isEmpty then return none
  let exact := receiver.spelling
  let keys := match receiver with | .named n (_::_) => [exact,n] | _ => [exact]
  let mut found := none
  for r in keys do
    for protocol in s.associated.protocols.getD r {} do
      for (label,_) in s.spellings (.protocol protocol) do
        let n := label ++ "_" ++ method
        let some c := s.find? n | continue
        let some id := c.frame.member | continue
        if id.name != method || id.protocol != protocol then continue
        unless s.associated.entries.contains (c.memberKey r) ||
            (s.package.isNone && s.associated.entries.contains (.group id.protocol r)) do continue
        let key := c.memberKey exact
        if let some (other,prior) := found then
          if other != key then
            throw s!"ambiguous method '{method}' on {ty}. Qualify the call with its interface"
          if prior <= n then continue
        found := some (key,n)
  return found.map Prod.snd

private def referenceMode (s : Callables) (f : Source.Formal) (actual : Option String) :=
  if f.type.any s.reborrows && !actual.any s.reborrows then "&" else ""

/-- A stored field cannot contain a reference. A named input may
    already be a reference, in which case it passes through. -/
def forwardedMode (s : Callables) (c : Callable) (lookup : String → Option String)
    (f : Source.Formal) (e : Expr) : String :=
  match c.mode f with
  | .read => s.referenceMode f (if let .name n := e then lookup n.text else none)
  | mode => mode.argument

structure Receiver where
  place : Expr
  ty : String

/-- Use the selected procedure's first live input to edit or borrow a
    place. A transfer still needs an explicit move. -/
def receiverMode (s : Callables) (c : Callable) (ty : String) : String := Id.run do
  let some f := c.frame.formals.find? (·.live) | return ""
  match c.mode f with
  | .edit => return "edit"
  | .read => return s.referenceMode f (some ty)
  | _ => return ""

def receiverInput (s : Callables) (c : Callable) (r : Receiver) : Expr × String :=
  (r.place,s.receiverMode c r.ty)

def receiverHeads (ty : String) : Except String (List String) := do
  let (name,args) ← Core.typeApplication ty
  if let ("ref",[pointee]) := (name,args) then
    return [name,(← Core.typeApplication pointee).1]
  return [name]

/-- A storage receiver can call a free procedure unless the full name is
    an instruction. Protocol and control namespaces keep their own rules. -/
private def physicalName (root name : String) : Bool :=
  Vive.Std.Library.all.any (·.name == root) ||
    ["call","edit","lock","ranges","split","table","type"].contains root ||
    ((Core.reservedTypeName root || ["borrow","fp","int","read","select","value"].contains root) &&
      Source.StorageOp.isVerb name)

private def receiverType? (s : Callables) (c : Callable) : Option Core.Ty := do
  let arg ← c.frame.formals.find? (·.live)
  return (← ({s with parameters := c.typeParams} : Callables).storageType? (← arg.type)).referent

/-- Substitution preserves a closed type and the outer constructor of an open
    type. Keep candidate order, including for different import qualifiers. -/
private def providerIndex (s : Callables) (names : Names) : Option (Core.Ty → Names) := Id.run do
  let mut exacts : Std.HashMap Core.Ty (List (Nat × (String × String))) := {}
  let mut heads : Std.HashMap UInt64 (List (Nat × (String × String))) := {}
  for n in names.reverse, i in [0:names.length] do
    let some ty := (s.find? n.1).bind s.receiverType? | return none
    if ty matches .var _ then return none
    if Core.TypeGrowth.isGround ty then
      exacts := exacts.insert ty ((i,n) :: exacts.getD ty [])
    else
      heads := heads.insert ty.headHash ((i,n) :: heads.getD ty.headHash [])
  return some fun ty => ((exacts.getD ty []).merge (heads.getD ty.headHash []) (·.1 ≥ ·.1)).map Prod.snd

/-- One lazy index per overloaded method, shared by procedures in the same file. -/
def indexProviders (s : Callables) : Callables :=
  let scope (members : MemberNames) :=
    members.fold (fun (out : MemberNames) key group =>
      if key matches .provider _ && group.names matches _ :: _ :: _ then
        let names := group.names
        out.insert key {names, select? := Thunk.mk fun _ => s.providerIndex names}
      else out) members
  {s with members := scope s.members,
          package := s.package.map fun p => {p with members := p.members.map scope} }

/-- Compare the providers of this spelling through the same aliases as
    an ordinary call. The first live input must match the actual receiver. -/
private def providerTarget? (s : Callables) (receiver : Core.Ty) (method : String) : Except String (Option String) := do
  let stem := (method.splitOn "<").head!
  let mut found := none
  for (name,owner) in s.spellings (.provider stem) (some receiver) do
    let some c := s.find? name | continue
    if c.modulePath.getD "" != owner then continue
    let some t := s.receiverType? c | continue
    unless (t.receiverBindings? receiver).isSome do continue
    -- A mixed module offers only callable source names. Import qualifiers
    -- for the same declaration resolve to one symbol.
    let some symbol := s.package.elim (some (name.splitOn ".").getLast!) (·.symbol? name) | continue
    let key := (c.modulePath,symbol)
    if let some (other,prior) := found then
      if other != key then
        throw s!"ambiguous method '{stem}' on {receiver.spelling} from '{prior}' and '{name}'. Use its full name"
      if prior <= name then continue
    found := some (key,name)
  return found.map fun (_,name) => name ++ method.drop stem.length

/-- Try type-specific methods before the free procedure in the caller's scope. -/
def methodTarget? [Monad m] [MonadLiftT (Except String) m] (s : Callables)
    (ty method : String) (allowFree : Bool) (findCall : String → m (Option String))
    (observe : Core.Ty → String → m Unit := fun _ _ => pure ()) : m (Option String) := do
  if ty == "mutbytes" && method == "write" then return none
  let spelling := (ty.splitOn "@").head!
  let written ← liftM (receiverHeads spelling)
  let select (heads : List String) := heads.findSomeM? fun head => findCall (head ++ "_" ++ method)
  if let some target ← select written then return some target
  let storage := s.storageType? ty
  if let some type := storage then
    observe type.referent method
    if let some target ← liftM (s.boundMember? ty method type.referent) then return some target
  if let some aliases := s.aliasScope.bind (·.get.toOption) then
    if written.any (fun n => (aliases.alias? n).isSome) then
      let expanded ← liftM (aliases.resolve s.parameters spelling)
      let heads ← liftM (receiverHeads expanded.spelling)
      if let some target ← select (heads.filter (!written.contains ·)) then
        return some target
  unless allowFree do return none
  if let some target ← findCall method then return some target
  let some receiver := storage | return none
  liftM (s.providerTarget? receiver.referent method)

def receiverTarget? [Monad m] [MonadLiftT (Except String) m] (s : Callables)
    (t : Token) (cursor : Cursor) (typeOf : String → m (Option String))
    (indexedType : Expr → m (Option String)) (findCall : String → m (Option String))
    (observe : Core.Ty → String → m Unit := fun _ _ => pure ()) : m (Option (Receiver × String)) := do
  let stem := Source.Targets.name t.text
  let root :: rest := stem.splitOn "." | return none
  if rest.isEmpty then return none
  let fields := rest.dropLast
  let key := ".".intercalate (root :: fields)
  let method := t.text.drop (key.length + 1)
  let start := cursor.placeExpr {t with text := root}
  let select := fun (owner : Expr) (name : String) =>
    let field := t.toSite.token name
    match cursor.values? with
    | some symbols => selectedField symbols owner field
    | none => Expr.field owner field
  let place := fields.foldl select start
  let named ← typeOf (selectedPath cursor.values? key)
  let some ty ←
    if named.isNone && ((fieldPath place).1 matches .index ..) then indexedType place else pure named
    | return none
  let allowFree := !s.package.any (·.qualifier root) && !physicalName root stem
  let some target ← s.methodTarget? ty method allowFree findCall observe | return none
  return some (⟨place,ty⟩,target)

def lookup (s : Callables) (target : String) : Except String (Option Callable) := do
  if !target.contains '<' then return s.find? target
  let (name,args) ← qualifiedApplication target
  (s.find? name).mapM fun c => c.specialize args

def insert (s : Callables) (name : String) (c : Callable) :=
  {s with own := s.own.insert name c, members := s.members.add name c}

def hide (s : Callables) (name : String) (line : Source.Line) :=
  {s with hidden := s.hidden.insert name line}

def declare (s : Callables) (name : String) (c : Callable) (exportedOnly : Bool) (peer? : Option String := none) :=
  let s := match c.modulePath,peer? with
    | some file,some peer =>
      let target := Source.peerPath file peer
      {s with grants := s.grants.insert target ((name,c) :: s.grants.getD target [])}
    | _,_ => s
  if exportedOnly && c.origin.words.head? == some "private" then s.hide name c.origin
  else s.insert name c

def forPeer (s : Callables) (file : String) (deps : Source.Reachable.Imports) : Callables := Id.run do
  let some requests := s.grants[file]? | return s
  let visible := Source.importsFor deps file
  let mut peerCalls := {}
  for (name,c) in requests do
    if s.shared.contains name || !c.modulePath.any visible then continue
    let candidate := if peerCalls.contains name then none else some c
    peerCalls := peerCalls.insert name candidate
  return {s with peerCalls}

def withImplementation (s : Callables) (d : Source.Declaration) : Callables := Id.run do
  match d.words with
  | "impl" :: name :: receiver :: params =>
    let types := d.body.toList.filterMap fun l => match l.words with
      | ["type",n,t] => some (n,t)
      | _ => none
    let key := if params.isEmpty then receiver else (receiver.splitOn "<").head!
    return {s with associated := s.associated.insert (.group name key) (.named types params)}
  | ["dynamic",spec,receiver] | ["record",receiver,"dynamic",spec] =>
    let .ok (name,args) := qualifiedApplication spec | return s
    return {s with associated := s.associated.insert (.group name receiver) (.ordered args)}
  | _ => return s

/-- Build the shared index before attaching it to any caller. Keep just the
    declaration site of a private procedure for failed lookups. -/
def publish (scope declarations : Callables) (symbol : String → String := id) : Callables :=
  let typeOrigins := declarations.typeOrigins.fold (fun m n origins => m.insert n (origins ++ m.getD n [])) scope.typeOrigins
  let grants := declarations.grants.fold (fun index file entries =>
    let names := entries.map fun (n,c) => (symbol n,c)
    index.insert file (names ++ index.getD file [])) scope.grants
  let emptyOwners := scope.emptyOwners.union declarations.emptyOwners
  let scope := {scope with grants,typeOrigins,emptyOwners,aliases := declarations.aliases ++ scope.aliases,
                            associated := scope.associated.combine declarations.associated}
  let scope := declarations.hidden.fold (fun s n l => s.hide (symbol n) l) scope
  declarations.own.fold (fun s n c =>
    if c.origin.words.head? == some "private" then s.hide (symbol n) (declarations.hidden[n]?.getD c.origin)
    else
      let target := symbol n
      let members := if c.frame.providerMethod?.isSome || c.frame.member.any (fun m => target == m.protocol ++ "_" ++ m.name)
        then s.members.add target c else s.members
      {s with shared := s.shared.insert target c, members}) scope

def withLocals (s declarations : Callables) :=
  let s := if s.aliasScope.isSome then s else {s with aliases := declarations.aliases}.bindAliases
  let members := declarations.members.fold (fun (m : MemberNames) k group =>
    m.insert k {names := group.names ++ (m.getD k {}).names}) s.members
  let nominals := if declarations.nominals.isEmpty then s.nominals else s.nominals.insertMany declarations.nominals
  let emptyOwners := declarations.localFills.foldl Std.HashSet.erase (s.emptyOwners.union declarations.emptyOwners)
  {s with own := declarations.own, emptyOwners, bindings := declarations.bindings, members,nominals,localTargets := declarations.localTargets,
          associated := s.associated.combine declarations.associated}

def toList (s : Callables) : List (String × Callable) :=
  let grants := s.peerCalls.toList.filterMap fun (n,c) =>
    if s.own.contains n || s.shared.contains n then none else c.map (n,·)
  grants ++ s.own.toList ++ s.shared.toList.filter fun (n,c) => !s.own.contains n && (s.bindings.contains n || s.visible c)

/-- Map the locations in a file's declarations after macro expansion. -/
def mapOrigins (s : Callables) (locate : Source.Line → Source.Line) :=
  {s with own := s.own.map fun _ (c : Callable) => {c with origin := locate c.origin},
          hidden := s.hidden.map fun _ line => locate line}

/-- Retain all spellings that an ordinary call could select. -/
def permitsFragment (s : Callables) (shapes : RecordShapes) (qualifier name : String) : Bool :=
  !intrinsic name && !["isolated","permit","invoke","edit","save","restore","copy","views","cleanup","tabulate"].contains name &&
    !s.contains name && (s.localTarget? name).isNone && (s.memberTarget? name).isNone &&
    (qualifier.isEmpty || !s.lexical (qualifier ++ name)) &&
    !s.localTargets.prefixes.any (fun p => s.contains (p ++ name)) &&
    !s.parameters.contains name &&
    let nominal := s.nominals.resolve name
    -- Package records can shadow a fragment before their fields are imported.
    (shapes.lookup? nominal).isNone && !s.fileScope.any (fun scope =>
      (scope.packageTypes.getD nominal []).any fun h => h.words.head? != some "private")

end Callables

/-- Resolve child selections using the same place and index types as calls.
    The closure holds the lexical names visible when this statement starts. -/
def RecordShapes.withSelections (shapes : RecordShapes) (calls : Callables) (symbols : Option ValueNames)
    (types bindings : Std.HashMap String String) (aliases : NamedPlaces := {})
    (procedure : Std.HashMap String String := {}) : Option ValueNames :=
  let find := fun root =>
    shapes.placeType? types ((boundPlace? bindings procedure root).getD root) <|>
      shapes.indexedAliasType? aliases root
  let select : Expr → MemberAccess → Option MemberOwner := fun base access => do
    if let .field name := access then guard (shapes.selectedNames.contains name)
    let ty ← placeEvidence shapes find base
    if let .field name := access then
      if let some child := shapes.selected? ty name then return .child child
    guard (shapes.payload? ty access).isSome
    return .payload
  let declared := fun e => (placeEvidence shapes find e).bind calls.storageType?
  let address : Expr → Option Expr := fun e => do
    let (root,ty) ← calls.byteReceiver? (m := Id) declared e
    let format ← ty.referent.packedFormat?
    guard (!format.isPacket)
    return .field root (e.site.token format.spelling)
  some {(symbols.getD {}) with selected? := some select, byteAddress? := address}

/-- A resident worker forms the window when it receives the selected
    element. Its bounds were evaluated in the caller's argument order. -/
structure ResidentWindows where
  suffixes : List (String × String) := []
  operands : List (String × String) := []

private def ResidentWindows.bound (w : ResidentWindows) (c : Callable) (v : String) : String × ResidentWindows := Id.run do
  if v.toNat?.isSome then return (v,w)
  if let some (key,_) := w.operands.find? (·.2 == v) then return (key,w)
  let mut key := "bound" ++ toString w.operands.length
  for _ in c.frame.formals do
    unless c.frame.formals.any (·.name == key) do break
    key := key ++ "_"
  return (key,{w with operands := w.operands ++ [(key,v)]})

def ResidentWindows.add (w : ResidentWindows) (c : Callable) (field first count : String) : ResidentWindows :=
  let (a,w) := w.bound c first
  let (n,w) := w.bound c count
  {w with suffixes := (field,"[" ++ a ++ "," ++ n ++ "]") :: w.suffixes}

def ResidentWindows.address (w : ResidentWindows) (field parent : String) :=
  parent ++ (w.suffixes.lookup field).getD ""

def ResidentWindows.input (w : ResidentWindows) (calls : Callables) (name ty : String) (edit : Bool) :=
  if (w.suffixes.lookup name).isSome then ((calls.window? ty edit).map Prod.snd).getD ty else ty

/-- The bounds may need the parent's extent. Its subscripts are already
    captured in leaf-to-root order, even if reading one had an effect. -/
def capturedParent (e : Expr) (slots : List String) : Expr :=
  match e with
  | .field base k => .field (capturedParent base slots) k
  | .index base site i =>
    match slots with
    | [] => e
    | name :: outer => .index (capturedParent base outer) site (.name (i.site.token name))
  | _ => e

end Vive.Surface.Frame
