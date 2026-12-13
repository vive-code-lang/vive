-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Operands

/-! Supply operands for a logical or physical call before evaluation.
    Explicit operands keep their positions and their written modes. -/
namespace Vive.Surface.Frame

/-- A bare range uses a declared default for an absent lexical input.
    A field range resolves its members and any requested lexical fallback. -/
def operandSources? (range : Option OperandRange) (fields : Expr → Option RecordShape)
    (target : Option Source.LogicalCall) (site : Site) (visible : String → Bool) :
    Option (String → Option OperandRange) := do
  if range matches some .scope then
    if let some values := target.bind (·.defaults?) then
      let defaults := Std.HashMap.ofList values
      return fun key => match defaults[key]? with
        | some n => if visible key then range else some (.fill (defaultLiteral site n))
        | none => range
  let some (.fields src fallback) := range | return fun _ => range
  let shape := fields src
  let product := shape.bind RecordShape.product
  guard (!fallback || product.isSome)
  let selectors := (shape.map (·.selectors.byName.get)).getD {}
  return fun key =>
    match selectors[key]? with
    | some parent => some (.fields (.field src (src.site.token parent)) fallback)
    | none => if !fallback || product.any (·.byName.get.contains key) then some (.fields src false) else some .scope

/-- The caller's visible name may open the selected field itself.
    Compare the resolved places before asking for an explicit choice. -/
def suppliedOperand (s : State) (label : Token) : Option OperandRange → Except ForwardError Expr
  | some (.fill e) => .ok e
  | some (.fields parent fallback) => do
    let value := Expr.field parent label
    if fallback && s.cursor.hasPlace label.text then
      let name := operandPath? value
      if name.map s.path != some (s.path label.text) then
        throw (.ambiguous (name.getD "selected field"))
    return value
  | _ => if s.cursor.hasPlace label.text then .ok (s.cursor.placeExpr label) else .error .missing

def State.sourceFields (s : State) := s.shapes.shapeOf? (fun n => s.types[s.path n]?)

/-- A constructor field, value parameter or fresh transfer supplies a
    destination for typed zero. Other inputs keep the scalar literal. -/
def filledValue (value : Expr) (byValue : Bool) (mode : String) : Expr :=
  match value with
  | .unary {text := "..", ..} atom => if byValue || mode == "move" then value else atom
  | _ => value

def FrameActual.range (arg : FrameActual) := arg.value matches .place ".."
def FrameActual.sourceRange (arg : FrameActual) := match arg.value with
  | .resident e => (operandRange? e matches some (.fields ..))
  | _ => false
def FrameActual.named? (arg : FrameActual) := arg.label?.map fun label => (label,{arg with label? := none})

def frameDefaults (c : Callable) := Std.HashMap.ofList ((c.frame.logical.bind (·.defaults?)).getD [])

def FrameActual.defaultInput (site : Site) (n : Int) : FrameActual :=
  ⟨none,.resident (defaultLiteral site n),none⟩

def forwardFrame (site : Token) (args : List FrameActual) (c : Callable) : Compile (List FrameActual) :=
  namedRange site args c.frame.formals FrameActual.range FrameActual.named? fun _ omitted overrides => do
    if !overrides.isEmpty && c.frame.entry.length != c.frame.formals.length then
      problem site "forward named places from an expanded frame"
    if let some (label,_) := overrides.find? (·.2.range) then
      problem label "expected one operand after the label"
    let defaults := frameDefaults c
    let names := inputLabels c.frame.logical
    let fallback := fun key => defaults[key]?.map (FrameActual.defaultInput site.toSite)
    placeOverrides omitted overrides (fun f => inputLabel names f.name) fun field =>
      forwardRole site field.name field.live FrameActual.place fallback (inputLabel names)

/-- A label fixes a frame position. Only a declared input default can
    fill a skipped position, never a vacant destination. -/
private def bindFrame (site : Token) (args : List FrameActual) (c : Callable) : Compile (List FrameActual) := do
  if args.any FrameActual.range then return ← forwardFrame site args c
  unless args.any (·.label?.isSome) do return args
  let fields := c.frame.formals
  if fields.length != c.frame.entry.length then problem site "named places require an expanded frame"
  let defaults := frameDefaults c
  let names := inputLabels c.frame.logical
  let supply := fun (f : Source.Formal) => defaults[f.name]?.map (FrameActual.defaultInput site.toSite)
  match namedSuffix "frame place" fields (fun f => inputLabel names f.name) args FrameActual.named? supply with
  | .ok bound => return bound
  | .error why => problem site why

def State.bufferWindows (s : State) :=
  s.calls.bufferWindows s.shapes (fun n => s.shapes.placeType? s.types (s.path n))

private def contextualInputs (windows : Callables.BufferWindows) (args : List FrameActual) (c : Callable) : Bool := Id.run do
  let mut typed := false
  let mut expanded := true
  for field in c.frame.entry do
    match field with
    | .slot f =>
      unless f.live do continue
      let some ty := f.type | continue
      if windows.slice ty then return true
      typed := typed || ty != "word"
    | _ => expanded := false
  return expanded && args.any fun arg => match arg.value with
    | .place name => name == "true" || name == "false" || (typed && name.front.isDigit)
    | _ => false

/-- A bare range can supply defaults. Scalar literals and buffer
    places can also need the type of the receiving input. -/
def bindsFrameInputs (windows : Callables.BufferWindows) (args : List FrameActual) (c : Callable) :=
  contextualInputs windows args c ||
    (c.frame.logical.any (fun h => h.defaults?.isSome || h.inputPaths?.isSome) && args.any FrameActual.range)

/-- Use the expression reader for typed literals. -/
private def inputAtom? (cursor : Cursor) (site : Site) (ty name : String) : Option Expr := do
  guard cursor.logicalFrame
  if name == "true" || name == "false" then
    guard (!cursor.hasPlace name)
    return .boolean site (name == "true")
  guard (ty != "word" && name.front.isDigit && (cursor.scalarEndpoint? ty .width).isSome)
  let t := site.token name
  if t.isDecimal then return .name t
  return .literal t (← number.value? name)

private def FrameActual.contextual (arg : FrameActual) (cursor : Cursor) (site : Site)
    (windows : Callables.BufferWindows) (f : Source.Formal) : FrameActual := Id.run do
  unless f.live do return arg
  if let .place src := arg.value then
    if let some e := f.type.bind (fun ty => inputAtom? cursor site ty src) then
      return {arg with value := .resident e}
  let e ← match arg.value with
    | .window .. => return arg
    | .resident e => pure e
    | .place src => pure (.name (site.token src))
  let some cut@(.window base _ i n) := windows.cut? f.type e | return arg
  let value : CallOperand := match fieldPath base with
    | (.name k,fields) => .window (".".intercalate (k.text::fields)) i n
    | _ => .resident cut
  return {arg with value, mode? := arg.mode?.filter (·.text != "&")}

def hasResidentName (names : NamedPlaces) (args : List FrameActual) : Bool :=
  !names.isEmpty && args.any fun arg => match arg.value with
    | .place n => n == ".." || names[n.takeWhile (· != '.')]?.any (!·.items.isEmpty)
    | _ => false

def Callable.namedInputs (callee : Callable) (site : Site) (fields : List Source.Formal)
    (args : List α) (expr : α → Expr) (unlabel : α → Expr → α) (literal : Expr → α) :=
  let defaults := (callee.frame.logical.bind (·.defaults?)).getD []
  let names := inputLabels callee.frame.logical
  declaredOperands "input" site defaults fields (·.name) args expr unlabel literal (inputLabel names)

private def CallOperand.term (x : CallOperand) (site : Site) (parent? : Option Expr := none) : Expr :=
  let base := fun n => parent?.getD (.name (site.token n))
  match x with
  | .place n => base n
  | .window n i count => .window (base n) site i count
  | .resident e => e

/-- A full frame inherits each live role's mode. A written loan
    already carries its own marker. -/
def Callable.frameInput (c : Callable) (site : Site) (f : Source.Formal) (arg : CallOperand)
    (parent? : Option Expr := none) : Expr :=
  let e := arg.term site parent?
  let marker := (c.mode f).argument
  if marker.isEmpty || (e matches .unary {text := "&", ..} _) then e
  else .unary (site.token marker) e

private def FrameActual.groupTerm (site : Site) (a : FrameActual) : Expr :=
  let value := a.value.term site
  match a.label? with
  | some label => .binary (label.toSite.token ":") (.name label) value
  | none => value

/-- A complete frame keeps explicit modes and destinations. Expand only
    known source groups at their declared widths before binding the rest. -/
private def frameGroups (site : Token) (args : List FrameActual) (c : Callable) : Compile (List FrameActual) := do
  unless args.any FrameActual.sourceRange do return args
  let st ← get
  let scope := (st.logical.map (·.inputGroups)).getD {}
  let place : Expr → String → FrameActual := fun e _ => match e with
    | .name t => .place t.text
    | _ => ⟨none,.resident e,none⟩
  let lookup := fun t => if st.cursor.hasPlace t.text then some (st.cursor.placeExpr t) else none
  match groupArguments scope c.frame.logical args c.frame.formals (FrameActual.groupTerm site.toSite)
      (fun arg _ => {arg with label? := none}) place (·.name) (fun _ _ => "") lookup (completeFrame := true) with
  | .ok expanded => return expanded
  | .error reason => problem site reason

/-- Expand aliases after filling the frame so an implicit edit selects
    the same resident as its fully written path. -/
def frameResidents (site : Token) (args : List FrameActual) (c : Callable)
    (buffers : Callables.BufferWindows := {}) : Compile (List FrameActual) := do
  let args ← bindFrame site (← frameGroups site args c) c
  let cursor := (← get).cursor
  let args := if contextualInputs buffers args c && args.length == c.frame.formals.length then
      args.zipWith (fun a f => a.contextual cursor site.toSite buffers f) c.frame.formals else args
  if cursor.fieldNames.isEmpty then return args
  return args.map fun arg => Id.run do
    let .place name := arg.value | return arg
    let root :: fields := name.splitOn "." | return arg
    let some path := cursor.fieldNames[root]? | return arg
    if path.items.isEmpty then return arg
    let expr := path.expression (site.toSite.token root)
    let place := fields.foldl (fun e f => selectedField (cursor.values?.getD {}) e (site.toSite.token f)) expr
    return {arg with value := .resident place}

def expandArguments (site : Token) (args : List Expr) (fields : List β)
    (key : β → String) (mode : β → Expr → String := fun _ _ => "")
    (byValue : β → Bool := fun _ => true) (target : Option Source.LogicalCall := none) : Compile (List Expr) := do
  let s ← get
  let scope := (s.logical.map (·.inputGroups)).getD {}
  let args ← if scope.widths.isEmpty then pure args else do
    let mk := fun (e : Expr) (m : String) => if m.isEmpty then e else .unary (e.site.token m) e
    let lookup := fun label => if s.cursor.hasPlace label.text then some (s.cursor.placeExpr label) else none
    match groupArguments scope target args fields id (fun _ e => e) mk key mode lookup with
    | .error reason => problem site reason
    | .ok xs => pure xs
  namedRange site args fields rangeArgument namedArgument? fun gap omitted overrides => do
    let range := operandRange? gap
    let current ← get
    let some select := operandSources? range current.sourceFields target gap.site current.cursor.hasPlace
      | problem site "a lexical fallback needs a known record source"
    let names := inputLabels target
    placeOverrides omitted overrides (inputLabel names ∘ key) fun field => do
      let label := gap.site.token (key field)
      match suppliedOperand (← get) label (select (key field)) with
      | .error reason => problem label (reason.message (inputLabel names label.text))
      | .ok value =>
        let requested := mode field value
        let marker := operandMode range requested
        let value := filledValue value (byValue field) requested
        return if marker.isEmpty then value else .unary (gap.site.token marker) value

end Vive.Surface.Frame
