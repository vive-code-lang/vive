-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.StorageOps
import Vive.Surface.Frame.OperationSyntax
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Operands

/-! Supply operands for a logical or physical call before evaluation.
    Explicit operands keep their positions and their written modes. -/
namespace Vive.Surface.Frame

private def scalarProperty (key : String) :=
  descriptorField key || key == "stride" || (EncodingPart.ofName? key).isSome

/-- A named product field transfers its place. A descriptor property or a
    field of a computed product supplies a value. -/
private def offerMode (v : Callables.InputViews) (e : Expr) : Source.SlotMode := Id.run do
  if e matches .window .. then return .value
  let .field _ key := e | return .place
  if computedInput e then return .value
  unless scalarProperty key.text do return .place
  let (.name root,fields) := fieldPath e | return .place
  let some ty := v.lookup root.text | return .place
  if v.shapes.residentField? ty fields (· == "stride") matches .ok none then return .value
  return .place

/-- Computed inputs keep their positions among the places and selectors. -/
structure StorageInputs where
  tokens : Array Token
  values : List (Source.Formal × Nat × Expr)
  transfer : Bool

def StorageInputs.signature (p : StorageInputs) : Callable :=
  let fields := p.values.map Prod.fst
  { modulePath := none, origin := default, typeParams := [],
    frame := { entry := fields.map .slot, err := ⟨true,[]⟩,
               ok := if p.transfer then ⟨false,fields.dropLast.map (·.name)⟩ else ⟨true,[]⟩,
               logical := some (if p.transfer then { consumed := .ofList ["item"], failure := ["item"] } else {}) } }

/-- Detach a value if the receiver can consume or overwrite it. An ordinary
    C provider also gets its own copy when its frame is opaque. -/
@[inline] def Callable.detachesInput (c : Callable) (f : Source.Formal)
    (complete : Bool) (snapshot : Unit → Bool) : Bool :=
  c.captureMode f == .edit || c.consumesValue f || (!complete && match c.origin.words with
    | "extern" :: "c" :: _ | "private" :: "extern" :: "c" :: _ =>
      (Source.workerOperand? c.origin.words).isNone && c.mode f == .read && snapshot ()
    | _ => false)

@[inline] def Callable.detachesValue (c : Callable) (f : Source.Formal)
    (complete : Bool) (calls : Callables) (shapes : RecordShapes) : Bool :=
  c.detachesInput f complete fun _ =>
    ((f.type.bind (calls.formalType? c)).bind (calls.snapshotParams? shapes)).any List.isEmpty

/-- An array already supplies a new slice descriptor at entry. -/
def Callables.lendsArray (s : Callables) (f : Source.Formal) (ty : String) :=
  f.type.any ({calls := s} : Callables.InputViews).slice && (s.storageType? ty matches some (.array ..))

private def Callables.sharedInput (s : Callables) (ty : String) :=
  s.reborrows ty || ({calls := s} : Callables.InputViews).slice ty

/-- A detached loan borrows the input slot, even when that slot declares its own lenders. -/
@[inline] def Callables.detachInput (calls : Callables) (shapes : RecordShapes) (ty : String) :=
  if shapes.isWord ty then ("set",ty)
  else if calls.sharedInput ty then ("borrow.place",unanchored ty) else ("dup",ty)

/-- An extra loan ends at its last use, including use through a returned lender. -/
@[inline] def Callables.canSkipInputDrop (calls : Callables) (shapes : RecordShapes)
    (reader detached : Bool) (ty : String) : Bool :=
  (detached && calls.sharedInput ty) || calls.canSkipDrop shapes reader ty

private inductive FinalInput where
  | place | offer | value | octet
  deriving BEq

private def needsSeedSlot (op : String) :=
  op matches "array.fill" | "buffer.fill" | "buffer.extend_to" | "view.write"

private def finalInput (op : String) : FinalInput :=
  match op with
  | "buffer.put" | "slots.put" | "compact.keep" | "prefix.put" | "slots.fill" | "cell.new" => .offer
  | _ => if op == "buffer.repeat" || needsSeedSlot op then .value
         else if octetSearch op then .octet else .place

private def itemType? (v : Callables.InputViews) (item : FinalInput) (store : String) : Option String := do
  if item == .octet then return "u8"
  match ← v.calls.storageType? (← v.lookup store) with
  | .array _ e | .arrayPrefix _ e | .view true e | .ref (.destinations e) => return v.calls.spelling e
  | ty => v.calls.residentResult? .take ty

private def scalarRead? (v : Callables.InputViews) (name : String) : Option String := do
  guard (!name.front.isDigit)
  let ty ← v.lookup name
  guard (ty != "word" && (v.shapes.isScalar ty || v.calls.reborrows ty))
  return ty

/-- A simple place can still require a scalar read or promotion. -/
private def compoundRow (v : Callables.InputViews) (cursor : Cursor) (item : FinalInput) : Bool := Id.run do
  let mut path := ""
  for i in [cursor.pos+2:cursor.tokens.size:2] do
    let t := cursor.tokenAt (i-1)
    let key := t.placeKey.unquoted.text
    if booleanWord t.text then return true
    if !path.isEmpty && (key == "extent" || scalarProperty key) then return true
    if path.isEmpty && !cursor.fieldNames.isEmpty &&
        (cursor.fieldNames[key]?).any (fun a => a.fields.getLast?.any (fun f => f.text == "extent")) then return true
    path := if path.isEmpty then key else path ++ "." ++ key
    let next := (cursor.tokenAt i).text
    if next == "." then continue
    if next == ")" then
      if item != .place && (key.front.isDigit || path != key) then return true
      if item == .offer then return false
      let some ty := scalarRead? v path | return false
      return item == .place || itemType? v item (cursor.tokenAt (cursor.pos+1)).placeKey.unquoted.text != some ty
    if next != "," then return true
    if (item == .place || i > cursor.pos+2) && (scalarRead? v path).isSome then return true
    path := ""
  return false

private def expressionRow? (op : String) (cursor : Cursor) (forms : List Source.StorageOp.Family) :
    Option (Array (Nat × Expr) × List Source.StorageOp.Role × Cursor) := do
  guard (!forms.isEmpty)
  let read : Parse (Nat × Expr) := do
    let pos := (← get).pos
    return (pos,← Callables.primitiveOperand op Parser.argument)
  let .ok args rest := (Surface.take *> Parser.arguments read) cursor | none
  let form ← forms.find? fun f => f.args.length == args.size || (f.extra.isSome && f.args.length < args.size)
  let roles := form.args ++ form.extra.elim [] (List.replicate (args.size-form.args.length))
  return (args,roles,rest)

/-- Read each value with the expression grammar. Other places and
    layout names keep their issuing scope. -/
private def storageInputs? (v : Callables.InputViews) (op : String) (operand : Parse String) (cursor : Cursor) :
    Option (StorageInputs × Cursor) := do
  guard ((cursor.tokenAt cursor.pos).text == "(")
  let item := finalInput op
  guard (compoundRow v cursor item)
  let s ← Source.StorageOp.catalog.get op
  let borrowing := referenceQuery op
  let sequence := sliceQuery op || op == "slice.get" || op == "span.load" || op == "span.len" ||
    op == "buffer.copy_from_slice" || op == "buffer.extend_from_slice"
  let forms := s.families.filter fun f => f.verbs.contains op &&
    (item != .place || borrowing || sequence || (s.group == .byte && f.args.contains .view) ||
      f.args.contains .word || f.extra == some .word)
  let (args,roles,rest) ← expressionRow? op cursor forms
  let mut tokens := Array.emptyWithCapacity args.size
  let mut values := []
  for (pos,e) in args, role in roles do
    let i := tokens.size
    let t := cursor.tokenAt pos
    let final := item != .place && i+1 == args.size
    let window := (e matches .window ..) && ((role == .view && s.group == .byte) || (sequence && role == .place))
    let lent := i > 0 && (borrowing || window)
    if role == .word || final || lent then
      tokens := tokens.push t
      let field : Source.Formal := if final then
        let ty := itemType? v item tokens[0]!.text
        let mode := if item == .offer then offerMode v e else .value
        { name := "item", type := ty, live := true, mode }
      else if lent then
        let ty := if role == .view then some "bytes" else if !window then none else do
          let .window parent .. := e | none
          let src ← v.shapes.placeEvidence v.lookup parent
          return (← v.calls.window? src false).2
        { name := "ref" ++ toString i, type := ty, live := true, mode := .read }
      else { name := "word" ++ toString i, type := some "word", live := true, mode := .value }
      values := (field,i,e) :: values
    else
      let .ok key _ := operand {cursor with pos} | none
      tokens := tokens.push {t.placeKey with text := key}
  return (⟨tokens,values.reverse,item == .offer⟩,rest)

def readPrimitive (views : Callables.InputViews) (op : String) (operand : Parse String) :
    Parse (Callables.PrimitiveArgs ⊕ StorageInputs) := do
  let some (inputs,rest) := storageInputs? views op operand (← get)
    | return .inl (← views.calls.primitiveArguments op operand)
  set rest
  return .inr inputs

/-- Materialize a word literal when the instruction reads its seed from a live slot. -/
def StorageInputs.supply [Monad m] (p : StorageInputs) (op : String) (names : List String)
    (materialize : String → m String) : m (List Token) := do
  let mut row := p.tokens
  for (_,i,_) in p.values, name in names do
    let x ← if i+1 == row.size && name.front.isDigit && needsSeedSlot op then
      materialize name else pure name
    row := row.modify i fun t => {t with text := x}
  return row.toList

/-- Keep the copy identity on a bare range when selecting its roles. -/
def rangeToken (gap : Expr) : Token :=
  match gap with | .name t => t | _ => gap.site.token ".."

def rangeLabel (gap : Expr) (key : String) : Token := {rangeToken gap with text := key}

/-- Index defaults and published paths once per forwarded range.
    A qualified input occupies one slot but can name several nested fields. -/
def operandSources (gap : Expr) (fields : Expr → Option RecordShape)
    (target : Option Source.LogicalCall) (groups : Source.InputGroups)
    (place : Token → Option Expr) : Analysis.NameIndex OperandRange :=
  let defaults := inputDefaults target
  let paths := Std.HashMap.ofList ((target.bind (·.inputPaths?)).getD [])
  match (operandRange? gap).getD .scope with
  | .scope => ⟨fun key => match defaults[key]? with
    | some n => .fill (defaultLiteral gap.site n)
    | none => match paths[key]? with
      | some (root :: rest) =>
        (place (rangeLabel gap root)).elim .scope fun src => lexical src rest
      | _ => .scope⟩
  | .fill value => ⟨fun _ => .fill value⟩
  | .fields src =>
    let shape := fields src
    ⟨fun key => project src shape defaults[key]? (paths.getD key [key])⟩
where
  project (src : Expr) (shape : Option RecordShape) (default? : Option Int) : List String → OperandRange
    | [] => .fields src
    | name :: rest => Id.run do
      let selected := shape.bind fun row => row.selectors.byName.get[name]?
      let base := selected.elim src fun parent => .field src (src.site.token parent)
      if let some n := default? then
        -- A selected child can have no readable layout in this file.
        let owner := if selected.isSome then fields base else shape
        if (owner.bind RecordShape.visible).elim selected.isSome (fun fs => !fs.byName.get.contains name) then
          return .fill (defaultLiteral gap.site n)
      let value := Expr.field base (gap.site.token name)
      return if rest.isEmpty then .fields value else project value (fields value) default? rest
  lexical (src : Expr) (rest : List String) : OperandRange := Id.run do
    if let name :: tail := rest then
      if let .name t := src then
        if groups.widths.contains t.text then
          let path := t.text ++ "." ++ name
          return lexical (.name {t with text := groups.members.getD path path}) tail
      return project src (fields src) none rest
    return .fields src

/-- A hidden path goes through the range's static selections and
    private copies in the same order as a written argument. -/
private def Callables.copiedTokens (calls : Callables) (range : TokenRole) (ts : Array Token) : Array Token := Id.run do
  let .copiedRange steps := range | return ts
  let bound := steps.foldr (fun step tokens => match step with
    | .select cells headers =>
      let env := cellBindings cells
      let sites := cellSites cells
      let lex : RowBinding.Lexical := {rows := calls.bodySites,headers,cells := sites}
      (RowBinding.walk (rowTemplate tokens) env 0 [] #[] sites lex).1
    | .copy line stamp =>
      let scope : Family.Scope := {sites := calls.bodySites}
      tokens.map (Logical.Static.copyToken (scope.privateRoots line) line stamp)) ts
  return selectOperands bound

/-- Each token keeps its supplier even in a forwarded field or index.
    Parse whitespace operands before restoring the range's printed site. -/
private def Callables.roleTokens? (calls : Callables) (path : String) (codes : Codes)
    (groups : Source.InputGroups) (range place : Token) (source? : Option StatementInput) : Option (Array Token) := do
  let qualify := Logical.qualifyOperands path codes groups calls.placeVisible
  let some arg := source?.filter (fun a => a.text.any (fun c => c == '[' || c == '.') || !groups.widths.isEmpty) |
    let ts := (selectorParts place).toArray
    if groups.widths.isEmpty then return ts
    return (← (qualify (ts.push (place.toSite.token "<eof>"))).toOption).pop
  -- The selected receiver may come from another row. Replay the
  -- members and indices where the operand was supplied.
  let copying := range.role matches .copiedRange _
  let source := if copying then range else place
  let raw ← (lex path arg.text 1).toOption
  let tokens := raw.map fun t =>
    let offset := t.column-1
    let marks := ({marks := arg.marks, holes := arg.holes} : LocalKey).slice offset t.width
    let t := {t with
      lexical := (arg.syntaxOffsets.lookup offset).getD true
      line := place.line, sourceLine := source.sourceLine, sourceColumn := source.sourceColumn
      part := if copying then .argument source.part arg.key offset else arg.part range.part offset}
    Logical.markedInput t marks.marks marks.holes
  let tokens := Logical.SetList.delimit tokens
  let tokens := (← (qualify (calls.copiedTokens range.role tokens)).toOption).pop
  let last := (← tokens.back?).column
  return tokens.map fun t =>
    {t with
      column := place.column
      width := if t.column == last then place.width else 0
      continuation? := place.continuation?}

private def rolePath? (calls : Callables) (cursor : Cursor) (codes : Codes) (groups : Source.InputGroups)
    (range t : Token) (source? : Option StatementInput) : Option Expr := do
  if groups.widths.contains t.text then return .name t
  if cursor.hasPlace t.text then return cursor.placeExpr t
  guard (t.text.front == '`' || Family.pathCell t.text)
  let parts ← calls.roleTokens? cursor.path codes groups range t source?
  guard (cursor.hasPlaceAt (← parts[0]?).placeKey.unquoted)
  let parts ← if parts.any (·.text.contains ':') then (codes.resolve cursor.path parts).toOption else some parts
  let tokens := parts.push (t.toSite.token "<eof>")
  let reader := (Parser.rangeSource >>= Parser.postfix) <* Surface.expect "<eof>"
  let .ok e _ := reader {cursor with tokens,pos := 0} | none
  return e

/-- A forwarded role denotes a group, a named place or a selected
    path. Resolve code members in the scope of their indices. -/
def Callables.roleOperand? (calls : Callables) (cursor : Cursor) (codes : Codes)
    (groups : Source.InputGroups) (range : Token) (role : ForwardedRole) : Option Expr :=
  let chosen := calls.declarationRole role
  rolePath? calls cursor codes groups range chosen.place chosen.source?

/-- Both the input graph and argument expansion must resolve a bare
    range at its own site, not by looking up the formal in the caller. -/
def Callables.forwardedOperand? (calls : Callables) (cursor : Cursor) (codes : Codes)
    (groups : Source.InputGroups) (label : Token) : Option Expr := do
  let role ← calls.selectedRole? cursor label (operand := true)
  calls.roleOperand? cursor codes groups label role

private def State.roleExpr? (s : State) :=
  s.calls.forwardedOperand? s.cursor s.codes s.logical.inputGroups

def State.operandSources (s : State) (gap : Expr) (fields : Expr → Option RecordShape)
    (target : Option Source.LogicalCall) :=
  Frame.operandSources gap fields target s.logical.inputGroups s.roleExpr?

def suppliedOperand (s : State) (label : Token) : OperandRange → Option Expr
  | .fill e | .fields e => some e
  | .scope => s.roleExpr? label

def State.inputViews (s : State) : Callables.InputViews :=
  -- Capturing the whole state would copy the producer cache on every insert.
  let {calls,shapes,types,bindings,projections,..} := s
  ⟨calls,shapes,(fun n => shapes.placeType? types (placePath bindings projections n)),!projections.isEmpty⟩

/-- A selector on a scalar, byte storage or a computed receiver needs its
    expression tree. Declared record fields can name physical frame places. -/
def Callables.InputViews.projectedOperand (v : Callables.InputViews) : Expr → Bool
  | .window src .. | .index src .. => v.projectedOperand src
  | .field base _ =>
    match (v.shapes.placeEvidence v.lookup base).bind v.calls.storageType? with
    | some ty => v.shapes.scalarCarrier ty.referent || Callables.byteStorage ty
    | none => true
  | src => compoundOperand src

def Callable.forwardedMode (c : Callable) (f : Source.Formal) (_ : Expr) :=
  (c.mode f).argument

/-- A constructor field, value parameter or fresh transfer supplies a
    destination for typed zero. Other inputs keep the scalar literal. -/
def filledValue (value : Expr) (byValue : Bool) (mode : String) : Expr :=
  match value with
  | .unary t@{text := "..", ..} atom =>
    if byValue || mode == "move" then .unary {t with role := .initializer} atom else atom
  | _ => value

/-- Reconstruct names with the original token's scope, including the
    declaration role chosen by a forwarding range. -/
def FrameActual.operand (arg : FrameActual) (fallback : Site) : Expr :=
  let origin := arg.origin?.getD (fallback.token "")
  let base := fun n => Expr.name {origin with text := n}
  match arg.value with
  | .place n => base n
  | .window n i count => .window (base n) origin.toSite i count
  | .resident e => e

def FrameActual.sourceRange (arg : FrameActual) := match arg.value with
  | .resident e => arg.label?.isNone && (operandRange? e).isSome
  | _ => false
def FrameActual.range (arg : FrameActual) := (arg.value matches .place "..") || arg.sourceRange
def FrameActual.named? (arg : FrameActual) := arg.label?.map fun label => (label,{arg with label? := none})

def FrameActual.input (e : Expr) : FrameActual := {mode?:=none,value:=.resident e}

/-- A physical frame shares logical projection and literal selection.
    Its bare roles can also name vacant destinations. -/
def frameSource (s : State) (label : Token) (c : Callable) (views : Callables.InputViews)
    (source : OperandRange) : Source.Field → Option FrameActual
  | .slot f => do
    if let .fill e := source then return .input (filledValue e f.byValue (c.mode f).argument)
    guard (f.live || (source matches .fields _))
    let e ← suppliedOperand s label source
    if !views.projectedOperand e then
      if let some t := storagePlace? e then return .atName t
    return .input e
  | _ => none

def forwardFrame (site : Token) (args : List FrameActual) (c : Callable)
    (views : Callables.InputViews) : Compile (List FrameActual) :=
  namedRange site args c.frame.entry FrameActual.range FrameActual.named? fun gap omitted overrides => do
    if let some (label,_) := overrides.find? (fun p => p.2.value matches .place "..") then
      problem label "expected one operand after the label"
    let s ← get
    let operand := gap.operand site.toSite
    let select := s.operandSources operand views.fields c.frame.logical
    let at_ := rangeToken operand
    let label := inputLabel (inputLabels c.frame.logical) ∘ frameKey
    placeOverrides omitted overrides label fun f name => do
      let source := select.get (frameKey f)
      match frameSource s {at_ with text := name} c views source f with
      | some input => return input
      | none =>
        if f matches .slot {live:=true, ..} then problem at_ (missingPlace name)
        else s.forwardRole at_ name (requiredPlace f) FrameActual.atName

/-- A word can be immediate. Other scalar literals take the declared
    precision, and read-only projections name a field in place. -/
private def inputAtom? (cursor : Cursor) (origin : Token) (views : Callables.InputViews)
    (c : Callable) (f : Source.Formal) (ty name : String) : Option CallOperand := do
  if !name.front.isDigit then
    guard (f.mode == .read || f.byValue)
    let loan := c.logical && ((views.lookup name).bind views.shapes.scalarLoan?).isSome
    guard (loan || name.contains '.' || cursor.fieldNames[name]?.any fun path =>
      path.projected && (c.logical || (views.lookup path.root).any views.calls.reborrows))
    let root :: keys := name.splitOn "." | none
    guard ((cursor.hasPlace root || (root.startsWith "#" && (views.lookup root).isSome)) &&
      !views.calls.reborrows ty)
    let actual := (views.lookup name).getD ty
    guard (loan || (views.calls.storageType? actual).any Core.Ty.isScalar)
    let mut place := cursor.placeExpr {origin with text := root}
    for key in keys do place := .field place (origin.toSite.token key)
    return .resident place
  let scalar ← if c.typeParams.isEmpty then views.calls.storageType? ty
    else views.calls.formalType? c ty
  if scalar == .word then return .place (number.decimal name)
  guard (scalar.isScalar || (scalar matches .var _))
  let t := origin.toSite.token name
  if t.isDecimal then return .resident (.name t)
  return .resident (.literal t (← number.value? name))

private def FrameActual.contextual (arg : FrameActual) (cursor : Cursor) (site : Site)
    (windows : Callables.InputViews) (c : Callable) (f : Source.Formal) : FrameActual := Id.run do
  let some ty := f.type | return arg
  unless f.live do return arg
  if let .place src := arg.value then
    let f := if arg.writeback?.isSome then {f with mode := .read} else f
    if let some value := inputAtom? cursor (arg.origin?.getD (site.token src)) windows c f ty src then
      return {arg with value}
  if let .resident e := arg.value then
    if let some n := wordConstant? e then
      if f.mode == .edit && windows.calls.formalType? c ty == some .word then
        return {arg with value := .place (toString n)}
  if ty == "word" then return arg
  let some cut@(.window base _ i n) := windows.cut? f.type (arg.operand site) | return arg
  let value : CallOperand := match fieldPath base with
    | (.name k,fields) => .window (".".intercalate (k.text::fields)) i n
    | _ => .resident cut
  return {arg with value, mode? := arg.mode?.filter (·.text != "&")}

def Callable.namedInputs (callee : Callable) (site : Site) (fields : List Source.Formal)
    (args : List α) (expr : α → Expr) (unlabel : α → Expr → α) (literal : Expr → α) :=
  let roles := callee.frame.logical
  declaredOperands "input" site (inputDefaults roles) fields (·.name) args
    (labeledOperand? expr unlabel) literal (inputLabel (inputLabels roles))

def immediateWord (name : String) := Core.wordLiteral? name matches .ok (some _)

/-- A full frame inherits the declared mode. A physical input can
    edit an indexed place. A loan or a computed selector such as
    a scalar's bits supplies no editable element. -/
def Callable.frameInput (c : Callable) (v : Callables.InputViews) (site : Site) (f : Source.Formal) (arg : FrameActual) : Expr :=
  let e := arg.operand site
  let mode := c.mode f
  let stored := mode == .frame && e.isIndexed && (v.shapes.placeEvidence v.lookup (Expressions.storedReceiver e)).isSome &&
    !(f.type.bind (v.calls.formalType? c)).any Core.Ty.isBorrowed
  let marker := if stored then "edit" else mode.argument
  let keep := match e with
    | .name n => marker == "edit" && immediateWord n.text
    | .unary op _ => op.text == "&"
    | _ => false
  if marker.isEmpty || keep || (marker == "move" && computedInput e) then e
  else .unary (site.token marker) e

private def FrameActual.groupTerm (site : Site) (a : FrameActual) : Expr :=
  let value := a.operand site
  match a.label? with
  | some label => .binary (label.toSite.token ":") (.name label) value
  | none => value

/-- Align each explicit end by storage width. Open a declared group
    when a supplied operand crosses its boundary. Omitted groups
    keep their names for forwarding. -/
@[specialize] private def framePositions (calls : Callables) (scope : Source.InputGroups)
    (layout : CallLayout) (args : List FrameActual)
    (slot : Source.Field → α) (bundle : String → List Source.Field → α) : List α := Id.run do
  let fields := layout.callee.frame.entry
  if calls.frames.isEmpty || (layout.slots?.isSome && !args.any (fun a => (marker? a).isSome)) then
    return fields.map slot
  let positional := args.filter (·.label?.isNone)
  let (before,rest) := positional.span fun a => !a.range || (sourceWidth? a).isSome
  let some (leading,remaining) := consume before fields false | return fields.map slot
  if rest.isEmpty then return leading ++ remaining.map slot
  let some (trailing,middle) := consume rest.tail.reverse remaining.reverse true | return fields.map slot
  return leading ++ middle.reverse.map slot ++ trailing.reverse
where
  marker? (a : FrameActual) : Option String := do
    let .place n := a.value | none
    guard (Source.hasMarker n '%')
    return n
  sourceWidth? (a : FrameActual) : Option Nat := do
    let .resident e := a.value | none
    groupRangeWidth? scope (operandRange? e)
  consume (xs : List FrameActual) (roles : List Source.Field) (back : Bool) :
      Option (List α × List Source.Field) := do
    let mut slots := roles
    let mut placed := #[]
    for a in xs do
      let marker := marker? a
      let mut width := (sourceWidth? a).getD 1
      if let some key := marker then
        if let f@(.group g) :: tail := slots then
          if FrameSyntax.storageKey g == key then
            placed := placed.push (slot f)
            slots := tail
            continue
        width := (← calls.frame? key).1.fields.length
      let mut chunk := []
      for _ in [:width] do
        if let f@(.group _) :: tail := slots then
          let members ← CallLayout.atCut.expand calls layout.callee.modulePath f
          slots := (if back then members.reverse else members) ++ tail
        let field :: tail := slots | none
        if marker.isNone then placed := placed.push (slot field) else chunk := field :: chunk
        slots := tail
      if let some n := marker then placed := placed.push (bundle n (if back then chunk else chunk.reverse))
    return (placed.toList,slots)

/-- Count the resident places before the two written ends of a handler's
    range. Their names are immaterial to the alignment. -/
@[specialize] def Callables.handlerFields (calls : Callables) (c : Callable) (skip : Nat) (args : List String)
    (slot : Source.Field → α) (bundle : String → List Source.Field → α) : List α :=
  if skip == 0 || calls.frames.isEmpty || !args.contains ".." then (c.argumentFields skip).map slot else
    let written := List.replicate skip (FrameActual.place "") ++ args.map FrameActual.place
    (framePositions calls {} (c.cutFrame []).layout written slot bundle).drop skip

/-- Open source groups, align a forwarding range, then bind labels and
    input defaults against the same ordered formals. -/
private def bindFrame (site : Token) (args : List FrameActual) (layout : CallLayout)
    (views : Callables.InputViews) : Compile (List FrameActual) := do
  let c := layout.callee
  let roles := c.frame.logical
  let range := args.any FrameActual.range
  unless range || args.any (·.label?.isSome) || ((roles.bind (·.defaults?)).isSome && args.length < c.frame.entry.length) do
    return args
  let s ← get
  let fields := framePositions views.calls s.logical.inputGroups layout args id (fun n _ => .group n)
  let args ← if args.any FrameActual.sourceRange then do
      let place : Expr → String → FrameActual := fun e _ => match e with
        | .name t => .atName t
        | _ => .input e
      match groupArguments s.logical.inputGroups c.frame.logical args fields (FrameActual.groupTerm site.toSite)
          (fun arg _ => {arg with label? := none}) place frameKey (fun _ _ => "") (completeFrame := true)
          (available := s.calls.placeVisible) with
      | .ok expanded => pure expanded
      | .error why => problem site why
    else pure args
  if range && args.any FrameActual.range then
    return ← forwardFrame site args {c with frame.entry := fields} views
  match declaredOperands "frame place" site.toSite (inputDefaults roles) fields frameKey
      args FrameActual.named? FrameActual.input (inputLabel (inputLabels roles)) with
  | .ok bound => return bound
  | .error why => problem site why

/-- A success writeback and its input occupy one position until the
    fully bound frame is emitted as Core words. -/
def writebacks (args : List FrameActual) :=
  if args.any (·.writeback?.isSome) then args.map (·.writeback?) else []

/-- A staged argument reads the caller's word. The callee can edit
    the private copy, so evaluation needs no edit grant on the source. -/
def Callable.stagedInputs (c : Callable) (writes : List (Option Token)) : Callable :=
  if writes.isEmpty then c else
    let targets := writes.toArray
    let entry := c.frame.entry.mapIdx fun i field => match field,targets[i]? with
      | .slot f, some (some _) => Source.Field.slot {f with mode := .read}
      | _, _ => field
    {c with frame.entry := entry}

/-- Resolve destinations in order. A short list of marks leaves the remaining
    places untouched. Reverse the prefix onto that suffix in a tail call. -/
def writebackWords [Monad m] (destination : Token → m String)
    (places : List String) (marks : List (Option Token)) : m (List String) :=
  emit places marks []
where
  emit : List String → List (Option Token) → List String → m (List String)
    | src::xs, mark::rest, rev => do
      let result ← mark.mapM destination
      emit xs rest (result.elim (src :: rev) fun dst => dst :: "=>" :: src :: rev)
    | args,_,rev => pure (rev.reverseAux args)

/-- Permissions follow ordered source paths. An unnamed computation
    can only be selected by its frame position. -/
def frameNames (args : List FrameActual) := args.mapIdx fun i a => match a.value with
  | .place n | .window n .. => n
  | .resident e => match catalogName? (residentRoot e) with
    | some name => name.text
    | none => toString i

/-- Grants have no storage positions. Bind the remaining
    operands by the usual name and range rules, preserving both orders. -/
def suppliedFrame (site : Token) (args : List FrameActual) (layout : CallLayout)
    (views : Callables.InputViews) : Compile (List FrameActual × CallLayout) := do
  let c := layout.callee
  let finish (bound : List FrameActual) (layout : CallLayout) :=
    (bound, if views.calls.frames.isEmpty then layout else layout.atCut views.calls 0 (frameNames bound))
  let grant? (a : FrameActual) := match a.value with
    | .place n => if a.label?.isNone && Source.hasMarker n '@' then some n else none
    | _ => none
  if layout.slots?.isNone || args.any (fun a => (grant? a).isSome) then
    let (cut,places) := args.partition (fun a => (grant? a).isSome)
    let bound ← bindFrame site places {layout with callee := c.cutFrame []} views
    return finish (bound ++ cut) (c.cutFrame (cut.filterMap grant?)).layout
  return finish (← bindFrame site args layout views) layout

def frameResidents (site : Token) (args : List FrameActual) (c : Callable)
    (views : Callables.InputViews) (cursor : Cursor) : List FrameActual := Id.run do
  let fields := c.frame.entry
  unless args.length == fields.length do return args
  let args := args.zipWith (fun a field => match field with
    | .slot f => a.contextual cursor site.toSite views c f
    | _ => a) fields
  if cursor.fieldNames.isEmpty then return args
  return args.map fun arg => Id.run do
    let .place name := arg.value | return arg
    let root :: fields := name.splitOn "." | return arg
    let some path := cursor.fieldNames[root]? | return arg
    if path.items.isEmpty then return arg
    let here := arg.origin?.getD site
    let expr := path.expression {here with text := root}
    let place := fields.foldl (fun e f => selectedField cursor.values? e (here.toSite.token f)) expr
    return {arg with value := .resident place}

def expandArguments (site : Token) (args : List Expr) (fields : List β)
    (key : β → String) (mode : β → Expr → String := fun _ _ => "")
    (byValue : β → Bool := fun _ => true) (target : Option Source.LogicalCall := none) : Compile (List Expr) := do
  let s ← get
  let scope := s.logical.inputGroups
  let args ← if scope.widths.isEmpty then pure args else do
    let mk := fun (e : Expr) (m : String) => if m.isEmpty then e else .unary (e.site.token m) e
    match groupArguments scope target args fields id (fun _ e => e) mk key mode
        (available := s.calls.placeVisible) with
    | .error reason => problem site reason
    | .ok xs => pure xs
  namedRange site args fields rangeArgument namedArgument? fun gap omitted overrides => do
    let select := s.operandSources gap s.inputViews.fields target
    let names := inputLabels target
    placeOverrides omitted overrides (inputLabel names ∘ key) (supply s gap select)
where
  supply (s : State) (gap : Expr) (select : Analysis.NameIndex OperandRange) (field : β) (name : String) : Compile Expr := do
    let label := rangeLabel gap name
    let source := select.get (key field)
    let some value := suppliedOperand s label source
      | problem label (missingPlace label.text)
    let requested := mode field value
    let marker := operandMode source requested
    let value := filledValue value (byValue field) requested
    return if marker.isEmpty then value else .unary (gap.site.token marker) value

end Vive.Surface.Frame
