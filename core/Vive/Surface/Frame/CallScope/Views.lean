-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.LenderTypes
import Vive.Core.Check.Resolve.References
import Vive.Core.ExclusiveSlices.Children
import Vive.Surface.Frame.CallScope.Storage

/-! Select layouts, compare sequences and borrow windows from stored places. -/
namespace Vive.Surface.Frame

/-- The first cut takes its permissions from this lexical place. -/
def Expressions.wireSource (e : Expr) : Expr :=
  go e e
where
  go (place : Expr) : Expr → Expr
    | .window parent .. => go parent parent
    | .field root _ => go place root
    | _ => place

/-- A named fixed-width cut converts to a fresh word. Reuse that
    conversion up to the next write of the source place. -/
@[inline] def Expressions.cutPlace? (e : Expr) (place : String → String) (fixed : String → Bool) : Option String := do
  let .name n := e.windowEnd?.getD e | none
  let key := place n.text
  guard (fixed key)
  return key

/-- A computed length or conversion already has its own place. -/
@[inline] def Expressions.copyCut (later : Bool) (key : Option String) (value src : String) :=
  later && src == key.getD value && src.toNat?.isNone

/-- An endpoint must be ordered and representable even in a wrapping scope.
    Paired children use the exclusive end. Other loans use the length. -/
@[specialize] def Expressions.intervalLimit {m : Type → Type} [Monad m]
    (e : Expr) (first stop : String) (endpoint : Bool)
    (check : String → String → String → m Unit) (arith : Token → String → String → m String) : m String := do
  if let (some a,some b) := (first.toNat?,stop.toNat?) then
    let last := b + e.inclusiveEnd.toNat
    if a ≤ b && last < UInt64.size then return toString (if endpoint then last else last - a)
  if first != "0" then check "le" first stop
  let last ← if e.inclusiveEnd then do
      check "lt" stop (toString (UInt64.size - 1))
      arith (e.site.token "+%") stop "1"
    else pure stop
  if endpoint || first == "0" then return last
  arith (e.site.token "-%") last first

def packedValueType (format : Core.PackedFormat) : String :=
  format.precision.elim "word" IEEE.Precision.spelling

def orderedFormat? (width : String) := Core.PackedFormat.scalar? (width ++ "le")

def endianNames (format : Core.PackedFormat) :=
  let width := "u" ++ toString (8 * format.layout.bytes)
  (width ++ "le",width ++ "be")

structure OrderedField where
  source : Expr
  tag : Token
  format : Core.PackedFormat
  order : Expr

/-- Qualified names and selectors after a subscript denote the same
    ordered field. Keep the receiver and selector separate until evaluation. -/
def orderedField? (e : Expr) : Option OrderedField := do
  let .call t args := e | none
  if let #[order] := args then
    let (name,width) ← Identifier.qualified t.text
    return ⟨.name {t with text := name},t.selectorSite.token width,← orderedFormat? width,order⟩
  let #[src,order] := args | none
  let width ← t.indexedMethod?
  return ⟨src,{t with text := width},← orderedFormat? width,order⟩

namespace Callables

/-- Bare indices and single-item loops over these carriers both read words. -/
def wordView? (calls : Callables) (ty : String) : Option String :=
  match calls.storageType? ty with
  | some .bytes | some .mutbytes => some "bytes"
  | some .span => some "span"
  | some .owner => some "owner"
  | some (.ref .owner) => some "ref"
  | _ => none

private structure WindowSources where
  names : Array String := #[]
  roots : Std.HashSet String := {}
  projected : Bool := false
  nested : Bool := false

private def WindowSources.add (acc : WindowSources) (path : String) :=
  let name := if Core.ByteLiterals.quoted path then path else path.takeWhile fun c => c != '.' && c != '['
  let acc := {acc with projected := acc.projected || name != path}
  if acc.roots.contains name then acc else
    {acc with names := acc.names.push name, roots := acc.roots.insert name}

private def windowSources? [Monad m] [Alternative m] (place : String → String)
    (producer : Token → Array Expr → WindowSources → m WindowSources) : Expr → WindowSources → m WindowSources
  | .call {text := "if word", ..} ⟨[_,yes,no]⟩, acc => do
    windowSources? place producer no (← windowSources? place producer yes acc)
  | .window e .., acc | .unary {text := "edit", ..} e, acc
  | .unary {text := "&", ..} e, acc => windowSources? place producer e acc
  | .field e f, acc =>
    if let some (n,fields) := (Expr.field e f).namedSelector? Token.text then
      let path := if Core.ByteLiterals.quoted n.text then n.text else ".".intercalate (n.text :: fields)
      pure (acc.add (place path))
    else windowSources? place producer e {acc with projected := true}
  | .index e .., acc => windowSources? place producer e {acc with projected := true,nested := true}
  | .name n, acc => pure (acc.add (place n.text))
  | .call t args, acc => producer t args acc
  | _, _ => failure

/-- Search the unspecialized inputs once for the selected results. -/
private def elidedSource (calls : Callables) (c : Callable) := Thunk.mk fun _ =>
  let calls := {calls with parameters := c.typeParams}
  let parents := c.inputs.filterMap fun x => do
    let ty ← x.type.bind calls.storageType?
    guard (ty.isLoanResult && c.mode x != .take)
    return ({name := x.name,ty} : Core.Field)
  Core.loanSource? parents

private def lenders? (calls : Callables) (callee : Callable) (out : Source.Formal)
    (source := elidedSource calls callee) : Option (List String) := do
  let spelling ← out.type
  if let [_,roots] := spelling.splitOn "@" then return roots.split (fun c => c == '|' || c == '&')
  if let some receiver := callee.frame.openReceiver? then return [receiver]
  let parent ← source.get
  return [← parent (← {calls with parameters := callee.typeParams}.storageType? spelling)]

/-- These inputs can back a published loan or a scoped product. -/
def resultLenders (calls : Callables) (callee : Callable) (positionsOnly := false)
    (results := callee.successResults) : List String :=
  let source := elidedSource calls callee
  let lends := fun (ty : String) =>
    if ty.contains '@' then !positionsOnly || !(calls.storageType? ty).any Core.Ty.isLoan
    else !positionsOnly && (calls.storageType? ty).any Core.Ty.isLoanResult
  results.flatMap fun out =>
    if out.type.any lends then (lenders? calls callee out source).getD [] else []

/-- Explicit result places can carry loans from either exit. -/
def frameLenders (calls : Callables) (callee : Callable) : List String :=
  calls.resultLenders callee (results := callee.successResults ++ callee.failureResults)

abbrev Producer (m : Type → Type) := Token → Array Expr → m (Option (String × List Expr))

/-- Follow the actual operands selected by each producer, including
    those supplied by named arguments and forwarded groups. -/
private partial def producers [Monad m] (calls : Callables) (place : String → String)
    (captured? : String → String → Option String) (resolve : Producer m)
    (t : Token) (args : Array Expr) (acc : WindowSources) : OptionT m WindowSources := do
  let some (target,inputs) ← liftM (resolve t args) | failure
  -- Type arguments can add compatible parents. Use the unspecialized contract.
  let some callee := calls.find? (Source.Targets.name target) | failure
  let [out] := callee.successResults | failure
  let some anchors := lenders? calls callee out | failure
  let actuals := Std.HashMap.ofList ((callee.inputs.map (·.name)).zip inputs)
  anchors.foldlM (fun found root => do
    if let some arg := actuals[root]? then
      let simple := arg matches .name .. | .window (.name _) ..
      let found := if simple then found else {found with nested := true}
      windowSources? place (producers calls place captured? resolve) arg found
    else
      let some actual := captured? target root | failure
      pure (found.add actual)) acc

/-- A private expression can name its lenders even when several inputs
    have the same type. Core checks the backing on each return. -/
def expressionResult [Monad m] (calls : Callables) (place : String → String) (hint : String) (expr : Expr)
    (captured? : String → String → Option String) (resolve : Producer m) : m String := do
  let bare := unanchored hint
  let ty := TypeNames.storageName calls.parameters (calls.nominals.resolve bare)
  unless (calls.storageType? ty).any Core.Ty.isLoanResult do
    return if bare == hint then ty else ty ++ hint.drop bare.length
  let some sources ← (windowSources? place (producers calls place captured? resolve) expr {}).run | return ty
  if sources.names.any Core.ByteLiterals.quoted then return ty
  return ty ++ "@" ++ String.intercalate "|" sources.names.toList

def viewDescriptor (ty : Core.Ty) := ty.isWindow || (ty matches .slice _)

def entireWindow (first count : Expr) :=
  first matches .literal _ 0 && count matches .name {text := "..", ..}

/-- A single window or whole field initializes the destination directly.
    A further cut or index leaves an intermediate descriptor in that arm. -/
private def intermediateView (returned : Bool) : Expr → Bool → Bool
  | .call {text := "if word", ..} ⟨[_,yes,no]⟩, held =>
    intermediateView returned yes held || intermediateView returned no held
  | .call .., held => held || returned
  | .field src _, held | .unary _ src, held => intermediateView returned src held
  | .index src .., held => held || intermediateView returned src true
  | .window src _ i n, held =>
    held || (src matches .window .. | .call ..) || intermediateView returned src (!entireWindow i n)
  | _, _ => false

/-- A direct call can write the selected slot. When an arm needs
    another descriptor, first give each literal lender a local name. -/
def literalLenders [Monad m] (calls : Callables) (place : String → String) (ty : String) (e : Expr)
    (captured? : String → String → Option String) (resolve : Producer m) : m (Array String) := do
  unless !ty.contains '@' && (calls.storageType? ty).any Core.Ty.readsOctets do return #[]
  let some sources ← (windowSources? place (producers calls place captured? resolve) e {}).run | return #[]
  unless sources.nested || intermediateView false e false do return #[]
  return sources.names.filter Core.ByteLiterals.quoted

/-- Collect the distinct lenders in arm order, then check the live inputs once.
    Issuance checks the actual projection without executing the other arms. -/
def initialType [Monad m] (calls : Callables) (sig : Source.Signature) (place : String → String)
    (lookup : String → Option String) (ty : String) (e : Expr)
    (captured? : String → String → Option String) (resolve : Producer m) : m String := do
  unless e.isChoice && !ty.contains '@' do return ty
  let some target := calls.storageType? ty | return ty
  let intermediate := viewDescriptor target && intermediateView true e false
  let stored := target.readsOctets
  unless stored || (target matches .slice _ | .packedBytes true _) || intermediate do return ty
  let some sources ← (windowSources? place (producers calls place captured? resolve) e {}).run | return ty
  let mut pending := sources.roots
  let mut anchor := sources.projected || intermediate
  for f in sig.entry do
    if pending.isEmpty then break
    let .slot input := f | continue
    unless input.live && pending.contains input.name do continue
    let some src := input.type.bind calls.storageType? | return ty
    unless target.acceptsLoanOrigin src do return ty
    anchor := anchor || (stored && src.storedByteRoot)
    pending := pending.erase input.name
  for name in pending do
    let some parent := (lookup name).bind calls.storageType? | return ty
    unless target.isWindow && target.acceptsLoanOrigin parent do return ty
    anchor := anchor || (stored && parent.storedByteRoot)
  return if anchor then ty ++ "@" ++ String.intercalate "|" sources.names.toList else ty

def packet? (s : Callables) : Core.PackedFormat → Option Core.PackedFields
  | .packet id => s.packets[id.val]?
  | _ => none

/-- Reinterpretation first forgets the old layout through a raw byte
    reborrow. The following window has the requested layout. -/
def rawBridge? (s : Callables) (parent : Option String) (dst : Core.Ty)
    (receiver : Option String := none) : Option Core.Ty := do
  let dst := if dst matches .bytes | .mutbytes then (receiver.bind s.storageType?).getD dst else dst
  guard dst.packedFormat?.isSome
  let source ← s.storageType? (← parent)
  guard (source.packedFormat?.isSome && !dst.acceptsByteWindow source)
  return dst.byteCarrier

def layoutName? (s : Callables) (key : Token) : Option String :=
  if s.aliases.isEmpty then none else
  let (site,name?) := key.fieldOrigin
  name? <|> (s.scopeAt? site).elim (s.visibleType? key.text) (·.nominals[key.text]?)

/-- A fixed member denotes a value. A stream or layout selector
    denotes a view and takes its entire extent from the receiver. -/
inductive ByteSelection where
  | fixed (format : Core.PackedFormat) (offset : Nat)
  | layout (format : Option Core.PackedFormat)

def ByteSelection.member (f : Core.PackedField) : ByteSelection :=
  f.offset.elim (.layout (some f.format)) (.fixed f.format)

def ByteSelection.spelling : ByteSelection → String
  | .fixed fmt _ => packedValueType fmt
  | .layout fmt => (Core.Ty.bytesOf false fmt).spelling

def ByteSelection.view? (edit : Bool) : ByteSelection → Option Core.Ty
  | .fixed .. => none
  | .layout fmt => some (.bytesOf edit fmt)

def octetSequence (ty : Core.Ty) : Bool :=
  ty.sliceElement? == some .octet

def byteStorage (ty : Core.Ty) : Bool :=
  ty.octetCarrier.isByteView || octetSequence ty

def choiceView (ty : Core.Ty) :=
  ty.isWindow || ty.sliceElement?.isSome

def checkViewChoice (s : Callables) (a : Core.Ty) (raw : String) : Except String Unit := do
  if let some b := s.storageType? raw then
    if a != b && choiceView b && (viewDescriptor a || viewDescriptor b || octetSequence a && octetSequence b) then
      throw s!"The arms supply different views ({a.spelling} and {b.spelling}). Give the result a view type or select matching layouts and access in every arm."

def projectedType (elem : Core.Ty) (edit : Bool) (target : Option Core.Ty) : Core.Ty :=
  let write := edit || target.any Core.Ty.isExclusiveView
  if elem == .octet && target.any Core.Ty.isByteView then Core.Ty.bytesOf write none else .view write elem

def projectedWindow (ty : Option Core.Ty) (op := "bytes.window") : String :=
  if op == "bytes.window" && ty.any octetSequence then "view.open" else op

/-- A packed access on a descriptor is direct. Other owners lend
    their whole contiguous extent for the duration of this access. -/
def directPacked (ty : Core.Ty) : Bool :=
  ty.octetCarrier.isByteView || ty == .slice .octet

def packedCarrier (ty : Core.Ty) (editing : Bool) : String × String :=
  if editing then ("mutbytes","bytes.write")
  else if ty.octetCarrier.isByteView then ("bytes","bytes.read")
  else ("slice<u8>","slice.read")

def lengthOp (read_ : String) := if read_ == "slice.read" then "slice.len" else "bytes.len"

/-- A storage measurement keeps its meaning when a layout alias comes into scope. -/
def byteMeasure (ty : Core.Ty) (name : String) :=
  let storage := ty.octetCarrier
  (Core.Check.storageMeasure? storage name).isSome ||
    (name == "stride" && (Core.Check.viewStride? [] storage).isSome)

def byteSelection? (s : Callables) (ty : Core.Ty) (key : Token) : Option ByteSelection := do
  guard (byteStorage ty)
  let name := key.text
  if let some fmt := ty.packedFormat? then
    if name == "bytes" then return .layout none
    if let .packet packet := fmt then
      if let some field := s.packets[packet.val]?.bind (·[name]?) then
        return .member field
  if let some fmt := Core.PackedFormat.scalar? name then return .layout (some fmt)
  let alias ← s.layoutName? key
  guard (!byteMeasure ty name)
  let bound ← if s.parameters.contains alias then s.typeAt? key.fieldOrigin.1 name else some alias
  let fmt ← (s.storageType? bound).bind Core.Ty.packedFormat?
  return .layout (some fmt)

def byteName (s : Callables) (key : Token) :=
  key.text == "bytes" || s.packetKeys.contains key.text || (Core.PackedFormat.scalar? key.text).isSome ||
    (s.layoutName? key).any s.typeOrigins.contains

def byteProperty (s : Callables) (key? : Option Token) (field : String) :=
  field == "stride" || key?.any s.byteName

private def sharedElement? (ty : Core.Ty) := ty.sliceElement? <|> Core.ExclusiveSlices.element? ty

private def indexedSource? : Expr → Option Expr
  | .field src _ => indexedSource? src
  | .index src .. => indexedSource? src <|> some src
  | _ => none

/-- Selectors preserve the extent. Each cut becomes the receiver of
    the following selector, with bounds in the preceding layout's units.
    The client supplies lexical types. No coordinates are evaluated here. -/
def byteReceiver? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (e : Expr) : m (Option (Expr × Core.Ty)) :=
  visit e []
where
  stored (e : Expr) : m (Option (Expr × Core.Ty)) := do
    return ((← declared e).filter byteStorage).map (e,·)
  advance (r : Option (Expr × Core.Ty)) (e : Expr) : m (Option (Expr × Core.Ty)) := do
    if let .field _ key := e then
      let some (root,ty) := r | return ← stored e
      return ((s.byteSelection? ty key).bind (ByteSelection.view? false)).map (root,·)
    return r.map fun (_,ty) =>
      (e,if ty.isByteView then .bytesOf false ty.packedFormat? else .view false .octet)
  visit (e : Expr) (path : List Expr) : m (Option (Expr × Core.Ty)) :=
    let finish := fun root => path.foldlM advance root
    match e with
    | .window parent .. => visit parent (e :: path)
    | .field parent key =>
      if s.byteName key then visit parent (e :: path) else stored e >>= finish
    | .call {text := "if word", ..} ⟨[_,yes,no]⟩ => do
      let some (_,a) ← visit yes [] | finish none
      let some (_,b) ← visit no [] | finish none
      finish (if a == b && a.octetCarrier.isByteView then some (e,a) else none)
    | _ => stored e >>= finish

/-- A whole cut of a named byte view has its parent's complete field
    count. A prefix of a named view or fixed byte array has the checked
    endpoint as its count, but the cut must still run. -/
def cutCount? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (e : Expr) (place : String → String) (word : String → Bool) : m (Option (Expr ⊕ String)) := do
  let .field (.window parent _ (.literal _ 0) (.name n)) key@{text := "len", ..} := e | return none
  let whole := n.text == ".."
  let slot := place n.text
  unless whole || word slot do return none
  let source := fun (arg : Expr) => do
    return (← declared arg).filter fun t =>
      if whole then t.isByteView else (arg matches .name _) || (t matches .array _ .octet)
  let some (root,.packedBytes _ fmt) ← s.byteReceiver? source parent | return none
  unless fmt.layout.bytes > 1 && (!whole || (root matches .name _)) do return none
  return some (if whole then .inl (.field parent key) else .inr slot)

/-- The indexed application of a layout name selects byte order only on
    a byte receiver. A module or record can have a procedure of that name. -/
def orderedLayout? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (e : Expr) : m (Option Core.PackedFormat) := do
  let some p := orderedField? e | return none
  return (← s.byteReceiver? declared (Expressions.storedReceiver p.source)).map fun _ => p.format

/-- A byte layout fixes the value width. A typed octet keeps its element type. -/
def byteElement? (ty : Core.Ty) : Option String := do
  guard ty.isByteView
  return ty.packedFormat?.elim "word" packedValueType

/-- Byte access on a lexical place opens the written layout. A computed
    source must supply the descriptor before that access can run. -/
def directSelection? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (e base : Expr) : m (Option String) := do
  if projectsWindow e then
    if evaluated base then return none
    let some (_,ty) ← s.byteReceiver? declared base | return none
    if e matches .field .. then return some "word"
    return byteElement? ty
  if e matches .index .. then return (← s.orderedLayout? declared base).map packedValueType
  return none
where
  evaluated : Expr → Bool
    | .window parent .. | .field parent .. => evaluated parent
    | .call .. | .awaitTask .. => true
    | _ => false

def byteFieldType? (s : Callables) (ty : String) (key : Token) : Option String := do
  guard (s.byteName key)
  return (← s.byteSelection? (← s.storageType? ty) key).spelling

/-- Resolve the field on the underlying byte receiver. -/
@[inline] def byteField? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (base : Expr) (tag : Token) : m (Option (Expr × ByteSelection)) := do
  unless s.byteName tag do return none
  let some (root,ty) ← s.byteReceiver? declared base | return none
  return (s.byteSelection? ty tag).map (root,·)

def fixedMember? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (e : Expr) : m (Option (Expr × Core.PackedFormat × Nat)) := do
  let .field base key := e | return none
  unless s.packetKeys.contains key.text do return none
  let some (src,.fixed fmt offset) ← s.byteField? declared base key | return none
  return some (src,fmt,offset)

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
def comparableSequence? (t : Core.Ty) : Option Core.Ty :=
  match t with
  | .bytes | .mutbytes | .slice _ | .array .. | .ref (.array ..) | .view .. => some t.referent
  | _ => none

/-- A field read can borrow an array only from a visible root. Probe
    the type before capturing a place with the same spelling as a catalog. -/
@[inline] def arrayField? (s : Callables) (shapes : RecordShapes) (types : Std.HashMap String String)
    (resolve : String → String) (e : Expr) : Option Token := do
  let t ← storagePlace? e
  guard (!t.isColumn && s.placeVisible t)
  let .array .. ← comparableSequence? (← s.storageType? (← shapes.placeType? types (resolve t.text))) | none
  return t

private def octets (t : Core.Ty) := t.isOctetView || (t matches .array _ .octet | .slice .octet)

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
    | .view _ .octet => none
    | .view .. => some ("view.int_bytes", "view.len")
    | .slice .octet => some ("view.open", "slice.len")
    | .array _ .octet => some ("view.open", "array.len")
    | _ => none

def keepsCutLayout (parent : Core.Ty) (target : Option Core.Ty) :=
  (target.bind Core.Ty.packedFormat?).all fun fmt => parent.packedFormat?.all (· == fmt)

/-- The parent determines the element and unit of the bounds. A sequence
    lends a slice unless the destination or an edit requires a view. -/
def typedWindow? (parent : Core.Ty) (edit : Bool) (target : Option Core.Ty)
    (projection : Option Core.Ty := none) : Option (String × Core.Ty) := do
  guard (!edit || target.all Core.Ty.isExclusiveView)
  guard (keepsCutLayout (projection.getD parent) target)
  let writable := edit || target.any Core.Ty.isExclusiveView
  match parent with
  | .bytes | .mutbytes | .packedBytes .. | .view _ .octet =>
    let typed := parent.isOctetView && (target.getD parent matches .view _ .octet)
    let kind := if typed then Core.Ty.view writable .octet else .bytesOf writable parent.packedFormat?
    return ("bytes.window",kind)
  | .view _ elem => return ("view.open",.view writable elem)
  | .owner | .ref .owner | .span =>
    guard (!writable)
    return ("span.open",.span)
  | t =>
    let elem ← if writable then t.sliceElement? else sharedElement? t
    if edit || target.any Core.Ty.isTypedView || (elem == .octet && target.any Core.Ty.isByteView) then
      return ("view.open",.view writable elem)
    return ("slice.open",.slice elem)

/-- Hold a selected view only when the arms agree. A cut of a
    computed descriptor can retain packed units or an octet slice. -/
def heldDescriptor? {m} [Monad m] (s : Callables) (declared : Expr → m (Option Core.Ty))
    (e : Expr) : m (Option Core.Ty) := do
  if e.isChoice then return ← infer e
  unless e.isIndexed do return none
  return (← stored e).filter (·.byteCarrier == .bytes)
where
  stored (term : Expr) : m (Option Core.Ty) := do
    if let .field src key := term then
      if let some (_,role) ← s.byteField? declared src key then return role.view? false
    declared term
  infer : Expr → m (Option Core.Ty)
    | .call {text := "if word", ..} ⟨[_,yes,no]⟩ => do
      let some ty ← infer yes | return none
      return if (← infer no) == some ty then some ty else none
    | .window place .. => do
      let ty? ← if (place matches .window ..) || place.isChoice then
          pure ((← infer place).filter (fun t => t.isByteView || t == .slice .octet))
        else stored place
      let some ty := ty? | return none
      if let .array _ elem := ty then
        if let some src := indexedSource? place then
          if (← declared src) matches some (.view ..) then return some (.view false elem)
      return (inline typedWindow? ty false none).map Prod.snd
    | term => do
      return (← stored term).filter fun ty =>
        if term matches .name _ | .call .. then ty.isView || (ty matches .slice _)
        else ty.isByteView

def window? (s : Callables) (parent : String) (edit : Bool) (dest : Option String := none) :
    Option (String × String) := do
  let (op,ty) ← typedWindow? (← s.storageType? parent) edit (dest.bind s.storageType?)
  return (op,s.spelling ty)

/-- Separate a checked grant from an invocation that handles refusal
    locally or changes the incoming frame on that exit. -/
def argumentWindow? (s : Callables) (src : String) (f : Source.Formal) : Option (String × String) := do
  let parent ← s.storageType? src
  let target := f.type.bind s.storageType?
  let (op,ty) ← typedWindow? parent (target.getD parent).isExclusiveView target
  return (op,s.spelling ((target.filter Core.Ty.isByteView).getD ty))

def fullWindow (arg : Expr) : Expr :=
  .window arg arg.site (.literalAt arg.site 0) (.name (arg.site.token ".."))

/-- Capture a computed row before the loop bounds. Lexical places
    already carry their coordinates and permissions. -/
def traversal {m} [Monad m] (declared : Expr → m (Option Core.Ty))
    (value : Expr → m String) (arg : Expr) : m Expr := do
  let (edit,src) := match arg with
    | .unary op@{text := "edit",..} e => (some op,e)
    | _ => (none,arg)
  let capture := fun e => do return Expr.name (arg.site.token (← value e))
  if clipped src then return ← capture arg
  let root := (src.members id true).1
  unless (root matches .index ..) && root.bareName?.isNone do return arg
  if arg matches .index .. then
    if (← declared arg) == some .bytes then return ← capture arg
  let window := fullWindow src
  capture (edit.elim window (fun op => .unary op window))

/-- Hold the selected descriptor while later arguments run. -/
def selectedWindow? (e : Expr) : Option Expr :=
  if e.isChoice then some (fullWindow e) else none

/-- Only a type alias can hide the shared or exclusive slice constructor. -/
private def sliceInput (s : Callables) (edit : Bool) (ty : String) : Bool := Id.run do
  if ty.startsWith (if edit then "mutslice<" else "slice<") then return true
  if ty == "word" || s.aliases.isEmpty then return false
  let some scope := s.aliasScope.bind (·.get.toOption) | return false
  let head := ty.takeWhile fun c => c != '<' && c != '@'
  if (scope.alias? head).isNone then return false
  let some kind := s.storageType? ty | return false
  return if edit then (Core.ExclusiveSlices.element? kind).isSome else kind matches .slice _

/-- The caller's place types govern both record projections and implicit
    whole-buffer windows. The independent source reader supplies its own lookup. -/
structure InputViews where
  calls : Callables := {}
  shapes : RecordShapes := {}
  lookup : String → Option String := fun _ => none
  opened : Bool := false

def InputViews.slice (v : InputViews) := v.calls.sliceInput false
def InputViews.child (v : InputViews) := v.calls.sliceInput true

/-- Use the same selected place before and during range expansion.
    A named indexed place keeps its captured element type. -/
def InputViews.operandEvidence (v : InputViews) (aliases : NamedPlaces) (e : Expr) :=
  let lookup := fun name => v.lookup name <|> v.shapes.indexedAliasType? aliases name
  let place := fun x => v.shapes.placeEvidence lookup x v.opened
  place e <|> do
    -- Only a stored receiver has lexical evidence. The expression
    -- reader handles producers and indexed cuts. Trying to type a
    -- computed receiver here would rescan every layout prefix.
    guard (Expressions.producer? e).isNone
    let stored := fun x => (place x).bind v.calls.storageType?
    match e with
    | .index parent .. => byteElement? (← v.calls.byteReceiver? (m := Id) stored parent).2
    | .field parent key => return (← v.calls.byteField? (m := Id) stored parent key).2.spelling
    | _ => none

def InputViews.fields (v : InputViews) (e : Expr) :=
  (v.operandEvidence {} e).bind v.shapes.referent?

/-- Open the bounded child before lending a range to the callee. -/
def InputViews.childWindow? (v : InputViews) (parent : Expr) : Option Expr := do
  let .name n := parent | none
  guard (v.calls.sliceInput true (← v.lookup n.text))
  return fullWindow parent

/-- Select a whole descriptor in matching units. Core checks the grant. -/
private def wholeLoan (src dst : Core.Ty) :=
  (src.isTypedView && dst.isTypedView) || dst.acceptsWholeLoan src || src.sharesOctets dst

/-- Borrow a descriptor or the whole initialized range of a named sequence. -/
def wholeRead (s : Callables) (ty target : String) : Bool :=
  ty != "word" && (s.storageType? ty).any fun src =>
    ((src matches .ref _) && s.storageType? target == some src) ||
    src.isMemoryView || (src matches .slice _) ||
      ((src.isTypedView || src.sliceElement?.isSome) && (s.storageType? target).any (wholeLoan src))

/-- A field can lend through a reference to its resident storage. -/
@[inline] def wholeField (s : Callables) (target : Option String) (source : Unit → Option String) : Bool :=
  target.any fun t => t != "word" && (s.storageType? t).any fun dst =>
    ((dst matches .slice _) || dst.readsOctets) &&
    ((source ()).bind s.storageType?).any fun src => wholeLoan (.ref src) dst

/-- Select how an indexed sequence or byte descriptor lends its contents. -/
def indexedLoan? (s : Callables) (target : Option String) (src : String) (view : Bool) : Option ElementKind := do
  let ty ← target
  guard (ty != "word" && ty != src && unanchored ty != src)
  let dst ← s.storageType? ty
  guard (viewDescriptor dst)
  let item ← s.storageType? src
  if view then
    guard (dst.isWindow && (item matches .array ..))
    return .view
  if item == .bytes then
    guard (dst != .bytes && dst.readsOctets)
    return .descriptor
  guard (wholeLoan (.ref item) dst)
  return .resident

/-- A complete cut in the descriptor's units needs no bound calculation. -/
def wholeCut (parent first count : Expr) (src dst : Core.Ty) (stride : Nat) : Bool :=
  entireWindow first count && stride == 1 &&
    (if parent matches .name _ then wholeLoan src dst
     else ((fieldPath parent).1 matches .name _) && wholeLoan (.ref src) dst)

/-- A child lends from its own slice. Capture a buffer's initialized
    length or a cursor's unread length at the argument position. -/
@[inline] def InputViews.cut? (views : InputViews) (formal : Option String) (arg : Expr) : Option Expr := do
  if let .window parent site first count := arg then
    let full ← views.childWindow? parent
    guard (!formal.any views.child)
    return .window full site first count
  let src := match arg with | .unary {text := "&", ..} place => place | _ => arg
  guard (src matches .name .. | .field .. | .index ..)
  guard (formal.any views.slice)
  let ty ← views.calls.storageType? (← views.shapes.placeEvidence views.lookup src)
  guard (ty.referent matches .buf _ | .compact _)
  return fullWindow src

/-- An ordinary aggregate read can open a mutable parent at entry.
    A reference parameter borrows the evaluated field value unless
    the caller explicitly lends the original field. -/
def aggregatePlace (s : Callables) (shapes : RecordShapes) (types : Std.HashMap String String)
    (readOnly : Std.HashSet String) (c : Callable) (f : Source.Formal) (path : String) : Bool :=
  let root := path.takeWhile (· != '.')
  !readOnly.contains root &&
    !(f.type.bind fun ty => (s.typeScope.resolve c.typeParams (unanchored ty)).toOption).any
      (fun t => t.isScalar || t.isBorrowed) &&
    ((shapes.placeType? types path).bind s.storageType? matches some (.var _) | some (.named ..) | some (.array ..)) &&
    (types[root]?.bind s.storageType? matches some (.named ..))

structure PendingInput where
  pos : Nat
  formal : String
  ty : String
  op : String

structure InputReads where
  first : Std.HashMap String (Nat × Source.Formal) := {}
  pending : Array PendingInput := #[]
  positions : Option (List String) := none

/-- At entry, copy repeated aggregate reads and reborrow shared references or slices.
    Values captured before a later edit already have separate slots.
    Core can share view descriptors. -/
def InputReads.add (reads : InputReads) (s : Callables) (shapes : RecordShapes) (c : Callable) (f : Source.Formal)
    (types : Std.HashMap String String) (src : String) (pos : Nat) (window := false) : InputReads := Id.run do
  let formal := f.type.getD "word"
  if formal == "word" then return reads
  let reads := if !window && reads.positions.isNone && types[src]? != some formal then
      {reads with positions := some (s.resultLenders c (positionsOnly := true))}
    else reads
  let deferRead := fun (r : InputReads) ty op =>
    {r with pending := r.pending.push ⟨pos,f.name,ty,op⟩}
  let actual? (_ : Unit) := (shapes.placeType? types src).bind s.storageType?
  let repeated (_ : Unit) : InputReads := Id.run do
    if formal == "bytes" && !(actual? () matches some (.array ..)) then return reads
    let some (i,prior) := reads.first[src]? | return {reads with first := reads.first.insert src (pos,f)}
    let read := fun x => c.mode x matches .read | .value
    unless read prior && read f do return reads
    let some name := shapes.placeType? types src | return reads
    let some ty := s.storageType? name | return reads
    if (ty matches .ref _ | .slice _) && c.mode prior == .read && c.mode f == .read then
      return deferRead reads (unanchored name) "borrow.place"
    unless (ty matches .named .. | .array .. | .var _) && (s.snapshotParams? shapes ty).isSome do return reads
    if ty matches .array .. then
      let lends (x : Source.Formal) :=
        (x.type.bind fun t => (s.typeScope.resolve c.typeParams (unanchored t)).toOption).any
          Core.Ty.isLoanResult
      -- Each shared descriptor borrows the original array. If a value
      -- precedes the first descriptor, give that value the copy.
      if lends f then
        if lends prior then return reads
        return {reads with first := reads.first.insert src (pos,f),
                           pending := reads.pending.push ⟨i,prior.name,name,"dup"⟩}
    return deferRead reads name "dup"
  if window then
    return if c.mode f == .read && (actual? () matches some (.array ..)) then repeated () else reads
  -- A position can retain an implicit loan.
  -- Form its descriptor from the captured operand at call entry.
  if reads.positions.any (·.contains f.name) then
    let literal := src.front.isDigit
    let actual := if literal then some Core.Ty.word else actual? ()
    if let some ty := actual then
      let view? := match s.storageType? formal, ty with
        | some (.ref _), .ref _ => none
        | some (.ref _), _ => some (Core.Ty.ref ty)
        | some (.slice _), _ => (sharedElement? ty).map Core.Ty.slice
        | target, _ => target.filter Core.Ty.readsOctets
      if let some view := view?.filter (· != ty) then
        let slots := if literal then deferRead reads "word" "set"
          else if ty matches .array .. then repeated () else reads
        return deferRead slots (s.spelling view) "borrow.place"
  return repeated ()

/-- Lifted captures are appended after written arguments. Keep the
    captured address fixed and reborrow the first explicit reader if it
    would otherwise occupy the same Core loan slot. Later repetitions
    already have their own descriptors from `InputReads.add`. -/
def InputReads.separateCaptures (reads : InputReads) (s : Callables) (c : Callable)
    (types : Std.HashMap String String) (captures : List (String × CallMode)) : InputReads := Id.run do
  if captures.isEmpty || reads.first.isEmpty then return reads
  let mut pending := reads.pending
  for (src,mode) in captures do
    unless mode == .read do continue
    let some (pos,f) := reads.first[src]? | continue
    unless c.mode f == .read do continue
    let some ty := types[src]? | continue
    unless s.storageType? ty matches some (.ref _) | some (.slice _) do continue
    if pending.any (·.pos == pos) then continue
    pending := pending.push ⟨pos,f.name,unanchored ty,"borrow.place"⟩
  return {reads with pending}

/-- Keep these arguments as places. Core checks the layout and access mode. -/
def viewStorage (s : Callables) (ty : String) : Bool :=
  (s.storageType? ty).any fun t => t.referent matches .named .. | .array .. | .buf _ | .compact _

end Callables

/-- The parser and the operand reader must expand the same selected
    child, even when its owner is an indexed place alias. -/
def RecordShapes.selectionNames (shapes : RecordShapes) (symbols : Option ValueNames)
    (declared : Expr → Option String) : Option ValueNames :=
  let select : Expr → MemberAccess → Option MemberOwner := fun base access => do
    if let .field name := access then guard (shapes.selectedNames.contains name)
    shapes.owner? (← declared base) access
  some {(symbols.getD {}) with selected? := some select}

structure Sibling.Window where
  start : String
  count : String
  term : Expr
  deriving Inhabited

def Sibling.Window.actual (w : Sibling.Window) (src : String) := s!"{src}[{w.start},{w.count}]"

/-- A resident worker forms the window when it receives the selected
    element. Its bounds were evaluated in the caller's argument order. -/
structure ResidentWindows where
  bounds : List (String × Sibling.Window) := []
  operands : List (String × String) := []

private def ResidentWindows.bound (w : ResidentWindows) (v : String) : String × ResidentWindows := Id.run do
  if v.toNat?.isSome then return (v,w)
  if let some (key,_) := w.operands.find? (·.2 == v) then return (key,w)
  let key := Identifier.privatePrefix ++ "bound" ++ toString w.operands.length
  return (key,{w with operands := w.operands ++ [(key,v)]})

def ResidentWindows.add (w : ResidentWindows) (field first count : String) (term : Expr) : ResidentWindows :=
  let (a,w) := w.bound first
  let (n,w) := w.bound count
  {w with bounds := (field,⟨a,n,term⟩) :: w.bounds}

/-- The handler names a formal where the caller holds a captured word. -/
def ResidentWindows.extent? (w : ResidentWindows) (field : String) : Option (String × String) := do
  let ⟨a,n,_⟩ ← w.bounds.lookup field
  return ((w.operands.lookup a).getD a, (w.operands.lookup n).getD n)

def ResidentWindows.input (w : ResidentWindows) (calls : Callables) (name ty : String) (edit : Bool) :=
  if (w.bounds.lookup name).isSome then ((calls.window? ty edit).map Prod.snd).getD ty else ty

end Vive.Surface.Frame
