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

/-- Keep the copy identity on a bare range when selecting its roles. -/
def rangeToken (gap : Expr) : Token :=
  match gap with | .name t => t | _ => gap.site.token ".."

def rangeLabel (gap : Expr) (key : String) : Token := {rangeToken gap with text := key}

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
    let some src := place (rangeLabel gap (groups.members.getD root root)) | return .scope
    return if rest.isEmpty then .fields src else project src (fields src) none rest

private def State.roleExpr? (s : State) (label : Token) : Option Expr := do
  let t ← s.role? label
  guard (s.cursor.hasPlace t.text)
  return s.cursor.placeExpr t

def State.operandSources (s : State) (gap : Expr) (fields : Expr → Option RecordShape)
    (target : Option Source.LogicalCall) :=
  Frame.operandSources gap fields target s.logical.inputGroups s.roleExpr?

def suppliedOperand (s : State) (label : Token) : OperandRange → Option Expr
  | .fill e | .fields e => some e
  | .scope => s.roleExpr? label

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

/-- Reconstruct names with the original token's scope, including the
    declaration role chosen by a forwarding range. -/
def FrameActual.operand (arg : FrameActual) (fallback : Site) (parent? : Option Expr := none) : Expr :=
  let origin := arg.origin?.getD (fallback.token "")
  let base := fun n => parent?.getD (.name {origin with text := n})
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
def frameSources (site : Token) (gap : FrameActual) (c : Callable)
    (views : Callables.InputViews) (s : State) : Source.Formal → Option FrameActual :=
  let select := s.operandSources (gap.operand site.toSite) views.fields c.frame.logical
  fun f => match select f.name with
    | .scope => none
    | .fill e => some (.input (filledValue e f.byValue (c.mode f).argument))
    | .fields e =>
      let borrow := views.forwardedMode c f e == "&"
      some (.input (if borrow then .unary (e.site.token "&") e else e))

def forwardFrame (site : Token) (args : List FrameActual) (c : Callable) (views : Callables.InputViews) :
    Compile (List FrameActual) :=
  namedRange site args c.frame.formals FrameActual.range FrameActual.named? fun gap omitted overrides => do
    if let some (label,_) := overrides.find? (fun p => p.2.value matches .place "..") then
      problem label "expected one operand after the label"
    let s ← get
    let select := frameSources site gap c views s
    let names := inputLabels c.frame.logical
    placeOverrides omitted overrides (fun f => inputLabel names f.name) fun field =>
      match select field with
      | some input => pure input
      | none =>
        let at_ := rangeToken (gap.operand site.toSite)
        s.forwardRole at_ (inputLabel names field.name) field.live FrameActual.atName

/-- A label fixes a frame position. Only a declared input default can
    fill a skipped position, never a vacant destination. -/
private def bindFrame (site : Token) (args : List FrameActual) (c : Callable) (views : Callables.InputViews) :
    Compile (List FrameActual) := do
  if args.any FrameActual.range then return ← forwardFrame site args c views
  let fields := c.frame.formals
  let roles := c.frame.logical
  unless args.any (·.label?.isSome) || ((roles.bind (·.defaults?)).isSome && args.length < fields.length) do
    return args
  match declaredOperands "frame place" site.toSite (inputDefaults roles) fields (·.name)
      args FrameActual.named? FrameActual.input (inputLabel (inputLabels roles)) with
  | .ok bound => return bound
  | .error why => problem site why

/-- A scalar field is read in place, just like a selected range
    member. Its enclosing record need not be taken apart. -/
private def inputAtom? (cursor : Cursor) (origin : Token) (views : Callables.InputViews)
    (f : Source.Formal) (ty name : String) : Option Expr := do
  if !name.front.isDigit then
    guard (name.contains '.' && (f.mode == .read || f.byValue))
    let root :: keys := name.splitOn "." | none
    guard (cursor.hasPlace root && !views.calls.reborrows ty)
    let actual := (views.lookup name).getD ty
    guard ((views.calls.storageType? actual).any Core.Ty.isScalar)
    return keys.foldl (fun e k => .field e (origin.toSite.token k)) (cursor.placeExpr {origin with text := root})
  guard (ty != "word" && (cursor.scalarEndpoint? none ty (.query .width)).isSome)
  let t := origin.toSite.token name
  if t.isDecimal then return .name t
  return .literal t (← number.value? name)

private def FrameActual.contextual (arg : FrameActual) (cursor : Cursor) (site : Site)
    (windows : Callables.InputViews) (f : Source.Formal) : FrameActual := Id.run do
  let some ty := f.type | return arg
  unless f.live do return arg
  if let .place src := arg.value then
    if let some e := inputAtom? cursor (arg.origin?.getD (site.token src)) windows f ty src then
      return {arg with value := .resident e}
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

/-- A full frame inherits each live role's mode. A written loan
    already carries its own marker. -/
def Callable.frameInput (c : Callable) (site : Site) (f : Source.Formal) (arg : FrameActual)
    (parent? : Option Expr := none) : Expr :=
  let e := arg.operand site parent?
  let marker := (c.mode f).argument
  if marker.isEmpty || (marker == "move" && computedInput e) || (e matches .unary {text := "&", ..} _) then e
  else .unary (site.token marker) e

private def FrameActual.groupTerm (site : Site) (a : FrameActual) : Expr :=
  let value := a.operand site
  match a.label? with
  | some label => .binary (label.toSite.token ":") (.name label) value
  | none => value

/-- A complete frame keeps explicit modes and destinations. Expand only
    known source groups at their declared widths before binding the rest. -/
private def frameGroups (site : Token) (args : List FrameActual) (c : Callable) : Compile (List FrameActual) := do
  unless args.any FrameActual.sourceRange do return args
  let st ← get
  let scope := st.logical.inputGroups
  let place : Expr → String → FrameActual := fun e _ => match e with
    | .name t => .atName t
    | _ => .input e
  match groupArguments scope c.frame.logical args c.frame.formals (FrameActual.groupTerm site.toSite)
      (fun arg _ => {arg with label? := none}) place (·.name) (fun _ _ => "") (completeFrame := true) with
  | .ok expanded => return expanded
  | .error reason => problem site reason

/-- Resolve labels and forwarding before turning a named field into a
    captured scalar, a loan or a resident edit. -/
def suppliedFrame (site : Token) (args : List FrameActual) (layout : CallLayout)
    (views : Callables.InputViews) : Compile (List FrameActual) := do
  let c := layout.callee
  if layout.slots?.isSome then return ← bindFrame site (← frameGroups site args c) c views
  -- A group occupies one position until Core expands its private members.
  expandRangeM site args (c.frameOperands (·.name)) FrameActual.range fun gap roles => do
    let s ← get
    roles.mapM fun key => s.forwardRole (gap.origin?.getD site) key false FrameActual.atName

/-- Permissions follow ordered source paths. An unnamed computation
    can only be selected by its frame position. -/
def frameNames (args : List FrameActual) := args.mapIdx fun i a => match a.value with
  | .place n | .window n .. => n
  | .resident e => match catalogName? (residentRoot e) with
    | some name => name.text
    | none => toString i

def frameResidents (site : Token) (args : List FrameActual) (slots : List Source.Formal)
    (views : Callables.InputViews) (cursor : Cursor) : List FrameActual := Id.run do
  let args := if args.length == slots.length then
      args.zipWith (fun a f => a.contextual cursor site.toSite views f) slots else args
  if cursor.fieldNames.isEmpty then return args
  return args.map fun arg => Id.run do
    let .place name := arg.value | return arg
    let root :: fields := name.splitOn "." | return arg
    let some path := cursor.fieldNames[root]? | return arg
    if path.items.isEmpty then return arg
    let here := arg.origin?.getD site
    let expr := path.expression {here with text := root}
    let place := fields.foldl (fun e f => selectedField (cursor.values?.getD {}) e (here.toSite.token f)) expr
    return {arg with value := .resident place}

def expandArguments (site : Token) (args : List Expr) (fields : List β)
    (key : β → String) (mode : β → Expr → String := fun _ _ => "")
    (byValue : β → Bool := fun _ => true) (target : Option Source.LogicalCall := none) : Compile (List Expr) := do
  let s ← get
  let scope := s.logical.inputGroups
  let args ← if scope.widths.isEmpty then pure args else do
    let mk := fun (e : Expr) (m : String) => if m.isEmpty then e else .unary (e.site.token m) e
    match groupArguments scope target args fields id (fun _ e => e) mk key mode with
    | .error reason => problem site reason
    | .ok xs => pure xs
  namedRange site args fields rangeArgument namedArgument? fun gap omitted overrides => do
    let select := s.operandSources gap s.inputViews.fields target
    let names := inputLabels target
    placeOverrides omitted overrides (inputLabel names ∘ key) fun field => do
      let label := rangeLabel gap (inputLabel names (key field))
      let source := select (key field)
      let some value := suppliedOperand s label source
        | problem label (missingPlace label.text)
      let requested := mode field value
      let marker := operandMode source requested
      let value := filledValue value (byValue field) requested
      return if marker.isEmpty then value else .unary (gap.site.token marker) value

end Vive.Surface.Frame
