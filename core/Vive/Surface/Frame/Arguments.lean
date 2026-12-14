-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.StorageOps
import Vive.Surface.Frame.Arguments.Groups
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

private def scalarMember : Expr → Bool
  | .field _ key => scalarProperty key.text
  | _ => false

private def putOperands? (arity : Nat) : Parse (Option (Token × Array Expr)) := fun cursor => Id.run do
  if (cursor.tokenAt cursor.pos).text != "(" then return .ok none cursor
  let .ok args rest := (Surface.take *> Parser.arguments Parser.argument) cursor | return .ok none cursor
  if args.size != arity then return .ok none cursor
  let offer := args.back!
  let indexed := arity == 3 && !(args[1]! matches .name .. | .literal ..)
  unless computedInput offer || scalarMember offer || (indexed && offer.namedSelector?.isSome) do return .ok none cursor
  let some store := storagePlace? args[0]! | return .ok none cursor
  return .ok (some (store,args.extract 1 arity)) rest

/-- Read expression operands without changing the meaning of a named offer. -/
@[inline] def putInputs? (op : String) : Parse (Option (Token × Array Expr)) := fun cursor =>
  if op == "buffer.put" || op == "compact.keep" then putOperands? 2 cursor
  else if op == "slots.put" then putOperands? 3 cursor
  else .ok none cursor

inductive PutSource where
  | places (operands : List Token)
  | capture (mode : Source.SlotMode)

/-- A descriptor offers a scalar. A declared field transfers its place.
    A bare index needs no snapshot across a named field. -/
def putSource {m} [Monad m] (shapes : RecordShapes) (typeAt : String → m (Option String))
    (xs : List CallOperand) : m PutSource := do
  let .resident e := xs.getLast! | return .capture .place
  unless scalarMember e do return .capture .place
  let (.name root,fields) := fieldPath e | return .capture .place
  let some ty ← typeAt root.text | return .capture .place
  if shapes.residentField? ty fields (· == "stride") matches .ok none then return .capture .value
  let offer := {root with text := ".".intercalate (root.text :: fields)}
  return match xs with
    | [_] => .places [offer]
    | [.resident (.name index),_] => .places [index,offer]
    | _ => .capture .place

/-- Capture the coordinates and offer as call inputs. Only the offer is
    consumed on success. The store remains a primitive place. -/
def putFrame (op : String) (ty : Option String) (mode : Source.SlotMode) : Callable :=
  let index : Source.Formal := {name:="index",type:=some "word",live:=true,mode:=.value}
  let item : Source.Formal := {name:="item",type:=ty,live:=true,mode}
  let coords := if op == "slots.put" then [index] else []
  { modulePath := none, origin := default, typeParams := [],
    frame := { entry := (coords ++ [item]).map .slot,
               ok := ⟨false,coords.map (·.name)⟩, err := ⟨true,[]⟩,
               logical := some { consumed := .ofList ["item"], failure := ["item"] } } }

/-- Each word keeps its position among the written places and selectors. -/
structure WordInputs where
  tokens : List Token
  values : List (Nat × Expr)

private def wordRoles? (op : String) (arity : Nat) : Option (List Source.StorageOp.Role) := do
  let group ← Source.StorageOp.group? op
  let section_ ← Source.StorageOp.sections.find? (·.group == group)
  let form ← section_.families.find? fun f =>
    f.verbs.contains op && (f.args.length == arity || (f.extra.isSome && f.args.length < arity))
  return form.args ++ form.extra.elim [] (List.replicate (arity-form.args.length))

/-- Simple names, literals and qualified places need only the bare operand reader. -/
private def compoundRow (cursor : Cursor) : Bool := Id.run do
  if (cursor.tokenAt cursor.pos).text != "(" then return false
  for i in [cursor.pos+2:cursor.tokens.size:2] do
    if booleanWord (cursor.tokenAt (i-1)).text then return true
    let next := (cursor.tokenAt i).text
    if next == ")" then return false
    if next != "," then
      if next != "." then return true
      let key := (cursor.tokenAt (i+1)).text
      if key == "extent" || scalarProperty key then return true
  return false

/-- Word inputs use the expression grammar, where < can be a
    comparison. Place and layout positions retain their lexical bindings. -/
private def wordInputs? (op : String) (operand : Parse String) (cursor : Cursor) :
    Option (WordInputs × Cursor) := do
  guard (compoundRow cursor)
  let read : Parse (Nat × Expr) := do
    let pos := (← get).pos
    return (pos,← Callables.primitiveOperand op Parser.argument)
  let .ok args rest := (Surface.take *> Parser.arguments read) cursor | none
  let roles ← wordRoles? op args.size
  let positions := (roles.zipIdx.filter (fun (role,_) => role == .word)).map Prod.snd
  guard (positions.any fun i =>
    let (pos,e) := args[i]!
    (cursor.tokenAt pos).text == "(" || !(e matches .name .. | .literal ..))
  let tokens ← (roles.zip args.toList).mapM fun (role,pos,_) => do
    let t := cursor.tokenAt pos
    if role == .word then return t
    let .ok key _ := operand {cursor with pos} | none
    return {t with text := key}
  return (⟨tokens,positions.map fun i => (i,args[i]!.2)⟩,rest)

def readPrimitive (calls : Callables) (op : String) (operand : Parse String) :
    Parse ((List String × List Token) ⊕ WordInputs) := do
  let some (inputs,rest) := wordInputs? op operand (← get)
    | return .inl (← calls.primitiveArguments op operand)
  set rest
  return .inr inputs

def WordInputs.signature (p : WordInputs) : Callable :=
  let fields : List Source.Formal := p.values.map fun (i,_) =>
    { name := "word" ++ toString i, type := some "word", live := true, mode := .value }
  { modulePath := none, origin := default, typeParams := [],
    frame := { entry := fields.map .slot, ok := ⟨true,[]⟩, err := ⟨true,[]⟩, logical := some {} } }

def WordInputs.supply (p : WordInputs) (names : List String) : List Token := Id.run do
  let mut row := p.tokens.toArray
  for ((i,_),name) in p.values.zip names do
    row := row.modify i fun t => {t with text := name}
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
      if let some n := default? then
        if selected.isNone && (shape.bind RecordShape.visible).any (fun fs => !fs.byName.get.contains name) then
          return .fill (defaultLiteral gap.site n)
      let base := selected.elim src fun parent => .field src (src.site.token parent)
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
    | .select cells =>
      let env := Std.HashMap.ofList (cells.map fun (key,value,_) => (key,value))
      let sites := some fun key => (cells.lookup key).bind Prod.snd
      RowBinding.walk (rowTemplate tokens) env 0 [] #[] sites calls.bodySites
    | .copy line stamp =>
      let scope : Family.Scope := {sites := calls.bodySites}
      tokens.map (Logical.Static.copyToken (scope.privateRoots line) line stamp)) ts
  return selectOperands bound

/-- Each token keeps its supplier even when hidden in an indexed role.
    Parse whitespace operands before restoring the range's printed site. -/
private def Callables.roleTokens? (calls : Callables) (path : String) (codes : Codes)
    (groups : Source.InputGroups) (range : TokenRole) (place : Token) (source? : Option StatementInput) : Option (Array Token) := do
  let qualify := Logical.qualifyOperands path codes groups calls.placeVisible
  let some arg := source?.filter (fun a => a.text.contains '[' || !groups.widths.isEmpty) |
    let ts := (selectorParts place).toArray
    if groups.widths.isEmpty then return ts
    return (← (qualify (ts.push (place.toSite.token "<eof>"))).toOption).pop
  let raw ← (lex path arg.text 1).toOption
  let tokens := raw.map fun t =>
    let offset := t.column-1
    let marks := ({marks := arg.marks} : LocalKey).slice offset t.width
    let t := {t with
      line := place.line, sourceLine := place.sourceLine, sourceColumn := place.sourceColumn
      part := arg.part place.part offset}
    Logical.markedName t marks.marks
  let tokens ← (Logical.CodeScope.prepare path tokens).toOption
  let tokens := (← (qualify (calls.copiedTokens range tokens)).toOption).pop
  let last := (← tokens.back?).column
  return tokens.map fun t =>
    {t with
      column := place.column
      width := if t.column == last then place.width else 0
      continuation? := place.continuation?}

/-- A forwarded role denotes a group, a named place or a selected
    path. Resolve code members in the scope of their indices. -/
def Callables.roleOperand? (calls : Callables) (cursor : Cursor) (codes : Codes)
    (groups : Source.InputGroups) (range : TokenRole) (role : ForwardedRole) : Option Expr := do
  let t := calls.rowRole role.place
  if groups.widths.contains t.text then return .name t
  if cursor.hasPlace t.text then return cursor.placeExpr t
  guard (t.text.front == '`' || Family.pathCell t.text)
  let parts ← calls.roleTokens? cursor.path codes groups range t role.source?
  guard (cursor.hasPlaceAt (← parts[0]?).placeKey.unquoted)
  let parts ← if parts.any (·.text.contains ':') then (codes.resolve cursor.path parts).toOption else some parts
  let tokens := parts.push (t.toSite.token "<eof>")
  let reader := (Parser.rangeSource >>= Parser.postfix) <* Surface.expect "<eof>"
  let .ok e _ := reader {cursor with tokens,pos := 0} | none
  return e

private def State.roleExpr? (s : State) (label : Token) :=
  (s.selectedRole? label).bind (s.calls.roleOperand? s.cursor s.codes s.logical.inputGroups label.role)

def State.operandSources (s : State) (gap : Expr) (fields : Expr → Option RecordShape)
    (target : Option Source.LogicalCall) :=
  Frame.operandSources gap fields target s.logical.inputGroups s.roleExpr?

def suppliedOperand (s : State) (label : Token) : OperandRange → Option Expr
  | .fill e | .fields e => some e
  | .scope => s.roleExpr? label

def State.inputViews (s : State) : Callables.InputViews :=
  ⟨s.calls,s.shapes,fun n => s.shapes.placeType? s.types (s.path n)⟩

/-- Keep selectors on byte storage as expressions. Even an unresolved
    selector must retain its own scope through subscripts and windows. -/
def Callables.InputViews.projectedOperand (v : Callables.InputViews) : Expr → Bool
  | .window src .. | .index src .. => v.projectedOperand src
  | .field base _ =>
    let declared := fun src => (v.shapes.placeEvidence v.lookup src).bind v.calls.storageType?
    match declared base with
    | some ty => Callables.byteStorage ty
    | none => v.projectedOperand base || (v.calls.byteReceiver? (m := Id) declared base).isSome
  | _ => false

def Callables.InputViews.forwardedMode (views : Callables.InputViews) (c : Callable) :=
  views.calls.forwardedMode c views.lookup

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
    (select : Analysis.NameIndex OperandRange) : Source.Field → Option FrameActual
  | .slot f => do
    let source := select.get f.name
    if let .fill e := source then return .input (filledValue e f.byValue (c.mode f).argument)
    guard (f.live || (source matches .fields _))
    let e ← suppliedOperand s label source
    if let .scope := source then
      if let .name t := e then return .atName t
    let borrow := views.forwardedMode c f e == "&"
    return .input (if borrow then .unary (e.site.token "&") e else e)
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
    placeOverrides omitted overrides label fun f name =>
      match frameSource s {at_ with text := name} c views select f with
      | some input => pure input
      | none =>
        if f matches .slot {live:=true, ..} then problem at_ (missingPlace name)
        else s.forwardRole at_ name (requiredPlace f) FrameActual.atName

/-- A word can be immediate. Other scalar literals take the declared
    precision, and read-only projections name a field in place. -/
private def inputAtom? (cursor : Cursor) (origin : Token) (views : Callables.InputViews)
    (c : Callable) (f : Source.Formal) (ty name : String) : Option CallOperand := do
  if !name.front.isDigit then
    guard (name.contains '.' && (f.mode == .read || f.byValue))
    let root :: keys := name.splitOn "." | none
    guard (cursor.hasPlace root && !views.calls.reborrows ty)
    let actual := (views.lookup name).getD ty
    guard ((views.calls.storageType? actual).any Core.Ty.isScalar)
    return .resident <| keys.foldl (fun e k => .field e (origin.toSite.token k)) (cursor.placeExpr {origin with text := root})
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
    if let some value := inputAtom? cursor (arg.origin?.getD (site.token src)) windows c f ty src then
      return {arg with value}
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

/-- A full frame inherits the declared mode. A loan already has a
    marker, and a word immediate has no editable place. -/
def Callable.frameInput (c : Callable) (site : Site) (f : Source.Formal) (arg : FrameActual) : Expr :=
  let e := arg.operand site
  let marker := (c.mode f).argument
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

/-- Open source groups, align a forwarding range, then bind labels and
    input defaults against the same ordered formals. -/
private def bindFrame (site : Token) (args : List FrameActual) (c : Callable)
    (views : Callables.InputViews) : Compile (List FrameActual) := do
  let fields := c.frame.entry
  let args ← if args.any FrameActual.sourceRange then do
      let place : Expr → String → FrameActual := fun e _ => match e with
        | .name t => .atName t
        | _ => .input e
      let s ← get
      match groupArguments s.logical.inputGroups c.frame.logical args fields (FrameActual.groupTerm site.toSite)
          (fun arg _ => {arg with label? := none}) place frameKey (fun _ _ => "") (completeFrame := true) (available := s.calls.placeVisible) with
      | .ok expanded => pure expanded
      | .error why => problem site why
    else pure args
  if args.any FrameActual.range then return ← forwardFrame site args c views
  let roles := c.frame.logical
  unless args.any (·.label?.isSome) || ((roles.bind (·.defaults?)).isSome && args.length < fields.length) do
    return args
  match declaredOperands "frame place" site.toSite (inputDefaults roles) fields frameKey
      args FrameActual.named? FrameActual.input (inputLabel (inputLabels roles)) with
  | .ok bound => return bound
  | .error why => problem site why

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
    let bound ← bindFrame site places (c.cutFrame []) views
    return finish (bound ++ cut) (c.cutFrame (cut.filterMap grant?)).layout
  return finish (← bindFrame site args c views) layout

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
    match groupArguments scope target args fields id (fun _ e => e) mk key mode (available := s.calls.placeVisible) with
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
