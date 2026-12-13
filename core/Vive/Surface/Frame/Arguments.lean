-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Arguments.Groups
import Vive.Surface.Frame.CallScope.Arguments
import Vive.Surface.Frame.CallScope.Methods
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Operands

/-! Supply operands for a logical or physical call before evaluation.
    Explicit operands keep their positions and their written modes. -/
namespace Vive.Surface.Frame

def inputDefaults (target : Option Source.LogicalCall) :=
  Std.HashMap.ofList ((target.bind (·.defaults?)).getD [])

/-- Resolve the published path of each role before evaluating any operand.
    A qualified input occupies one slot but can name several nested fields. -/
def operandSources (gap : Expr) (fields : Expr → Option RecordShape)
    (target : Option Source.LogicalCall) (groups : Source.InputGroups)
    (place : Token → Option Expr) : String → OperandRange :=
  let defaults := inputDefaults target
  let paths := Std.HashMap.ofList ((target.bind (·.inputPaths?)).getD [])
  match (operandRange? gap).getD .scope with
  | .scope => fun key => match defaults[key]? with
    | some n => .fill (defaultLiteral gap.site n)
    | none => match paths[key]? with
      | some (root :: rest) => lexical root rest
      | _ => .scope
  | .fill value => fun _ => .fill value
  | .fields src =>
    let shape := fields src
    fun key => project src shape defaults[key]? (paths.getD key [key])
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
  lexical (root : String) (rest : List String) : OperandRange := Id.run do
    if let name :: tail := rest then
      if groups.widths.contains root then return lexical (root ++ "." ++ name) tail
    if groups.paths.contains root then return .scope
    let some src := place (gap.site.token (groups.members.getD root root)) | return .scope
    return if rest.isEmpty then .fields src else project src (fields src) none rest

def State.operandSources (s : State) (gap : Expr) (fields : Expr → Option RecordShape)
    (target : Option Source.LogicalCall) :=
  Frame.operandSources gap fields target ((s.logical.map (·.inputGroups)).getD {})
    (fun t => if s.cursor.hasPlace t.text then some (s.cursor.placeExpr t) else none)

def suppliedOperand (s : State) (label : Token) : OperandRange → Option Expr
  | .fill e | .fields e => some e
  | .scope => if s.hasRole label.text then some (s.cursor.placeExpr label) else none

def State.inputViews (s : State) : Callables.InputViews :=
  ⟨s.calls,s.shapes,fun n => s.shapes.placeType? s.types (s.path n)⟩

def Callables.InputViews.forwardedMode (views : Callables.InputViews) (c : Callable) :=
  views.calls.forwardedMode c views.lookup

/-- A constructor field, value parameter or fresh transfer supplies a
    destination for typed zero. Other inputs keep the scalar literal. -/
def filledValue (value : Expr) (byValue : Bool) (mode : String) : Expr :=
  match value with
  | .unary t@{text := "..", ..} atom =>
    if byValue || mode == "move" then .unary {t with role := .initializer} atom else atom
  | _ => value

private def CallOperand.term (x : CallOperand) (site : Site) (parent? : Option Expr := none) : Expr :=
  let base := fun n => parent?.getD (.name (site.token n))
  match x with
  | .place n => base n
  | .window n i count => .window (base n) site i count
  | .resident e => e

def FrameActual.sourceRange (arg : FrameActual) := match arg.value with
  | .resident e => arg.label?.isNone && (operandRange? e).isSome
  | _ => false
def FrameActual.range (arg : FrameActual) := (arg.value matches .place "..") || arg.sourceRange
def FrameActual.named? (arg : FrameActual) := arg.label?.map fun label => (label,{arg with label? := none})

def FrameActual.input (e : Expr) : FrameActual := ⟨none,.resident e,none⟩

/-- A physical frame shares logical projection and literal selection.
    Its bare roles can also name vacant destinations. -/
def frameSources (site : Token) (gap : FrameActual) (c : Callable)
    (views : Callables.InputViews) (s : State) : Source.Formal → Option FrameActual :=
  let select := s.operandSources (gap.value.term site.toSite) views.fields c.frame.logical
  fun f => match select f.name with
    | .scope => none
    | .fill e => some (.input (filledValue e f.byValue (c.mode f).argument))
    | .fields e =>
      let borrow := views.forwardedMode c f e == "&"
      some (.input (if borrow then .unary (e.site.token "&") e else e))

def forwardFrame (site : Token) (args : List FrameActual) (c : Callable) (views : Callables.InputViews) :
    Compile (List FrameActual) :=
  namedRange site args c.frame.formals FrameActual.range FrameActual.named? fun gap omitted overrides => do
    if !overrides.isEmpty && c.frame.entry.length != c.frame.formals.length then
      problem site "forward named places from an expanded frame"
    if let some (label,_) := overrides.find? (fun p => p.2.value matches .place "..") then
      problem label "expected one operand after the label"
    let s ← get
    let select := frameSources site gap c views s
    let names := inputLabels c.frame.logical
    placeOverrides omitted overrides (fun f => inputLabel names f.name) fun field =>
      match select field with
      | some input => pure input
      | none => s.forwardRole site (inputLabel names field.name) field.live FrameActual.place

/-- A label fixes a frame position. Only a declared input default can
    fill a skipped position, never a vacant destination. -/
private def bindFrame (site : Token) (args : List FrameActual) (c : Callable) (views : Callables.InputViews) :
    Compile (List FrameActual) := do
  if args.any FrameActual.range then return ← forwardFrame site args c views
  unless args.any (·.label?.isSome) do return args
  let fields := c.frame.formals
  if fields.length != c.frame.entry.length then problem site "named places require an expanded frame"
  let defaults := inputDefaults c.frame.logical
  let names := inputLabels c.frame.logical
  let supply := fun (f : Source.Formal) => defaults[f.name]?.map (FrameActual.input ∘ defaultLiteral site.toSite)
  match namedSuffix "frame place" fields (fun f => inputLabel names f.name) args FrameActual.named? supply with
  | .ok bound => return bound
  | .error why => problem site why

private def contextualInputs (windows : Callables.InputViews) (args : List FrameActual) (c : Callable) : Bool := Id.run do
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
  return expanded && typed && args.any fun arg => match arg.value with
    | .place name => name.front.isDigit
    | _ => false

/-- A bare range can supply defaults. Scalar literals and buffer
    places can also need the type of the receiving input. -/
def bindsFrameInputs (windows : Callables.InputViews) (args : List FrameActual) (c : Callable) :=
  contextualInputs windows args c ||
    (c.frame.logical.any (fun h => h.defaults?.isSome || h.inputPaths?.isSome) && args.any FrameActual.range)

/-- Use the expression reader for typed literals. -/
private def inputAtom? (cursor : Cursor) (site : Site) (ty name : String) : Option Expr := do
  guard cursor.logicalFrame
  guard (ty != "word" && name.front.isDigit && (cursor.scalarEndpoint? ty .width).isSome)
  let t := site.token name
  if t.isDecimal then return .name t
  return .literal t (← number.value? name)

private def FrameActual.contextual (arg : FrameActual) (cursor : Cursor) (site : Site)
    (windows : Callables.InputViews) (f : Source.Formal) : FrameActual := Id.run do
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

/-- A full frame inherits each live role's mode. A written loan
    already carries its own marker. -/
def Callable.frameInput (c : Callable) (site : Site) (f : Source.Formal) (arg : CallOperand)
    (parent? : Option Expr := none) : Expr :=
  let e := arg.term site parent?
  let marker := (c.mode f).argument
  if marker.isEmpty || (marker == "move" && computedInput e) || (e matches .unary {text := "&", ..} _) then e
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
    | _ => .input e
  match groupArguments scope c.frame.logical args c.frame.formals (FrameActual.groupTerm site.toSite)
      (fun arg _ => {arg with label? := none}) place (·.name) (fun _ _ => "") (completeFrame := true) with
  | .ok expanded => return expanded
  | .error reason => problem site reason

/-- Expand aliases after filling the frame so an implicit edit selects
    the same resident as its fully written path. -/
def frameResidents (site : Token) (args : List FrameActual) (c : Callable)
    (views : Callables.InputViews) : Compile (List FrameActual) := do
  let args ← bindFrame site (← frameGroups site args c) c views
  let cursor := (← get).cursor
  let args := if contextualInputs views args c && args.length == c.frame.formals.length then
      args.zipWith (fun a f => a.contextual cursor site.toSite views f) c.frame.formals else args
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
    match groupArguments scope target args fields id (fun _ e => e) mk key mode with
    | .error reason => problem site reason
    | .ok xs => pure xs
  namedRange site args fields rangeArgument namedArgument? fun gap omitted overrides => do
    let select := s.operandSources gap s.inputViews.fields target
    let names := inputLabels target
    placeOverrides omitted overrides (inputLabel names ∘ key) fun field => do
      let label := gap.site.token (inputLabel names (key field))
      let source := select (key field)
      let some value := suppliedOperand s label source
        | problem label (missingPlace label.text)
      let requested := mode field value
      let marker := operandMode source requested
      let value := filledValue value (byValue field) requested
      return if marker.isEmpty then value else .unary (gap.site.token marker) value

end Vive.Surface.Frame
