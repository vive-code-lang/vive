-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.CallScope.Views
import Vive.Surface.Frame.Forwarding
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.Scalar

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

private def sourceName? (src : Expr) : Option String :=
  if let some t := src.bareName? then some t.text
  else match src with
    | .field base field => (sourceName? base).map (· ++ "." ++ field.text)
    | _ => none

/-- The caller's visible name may open the selected field itself.
    Compare the resolved places before asking for an explicit choice. -/
def suppliedOperand (s : State) (label : Token) : Option OperandRange → Except ForwardError Expr
  | some (.fill e) => .ok e
  | some (.fields parent fallback) => do
    let value := Expr.field parent label
    if fallback && s.cursor.hasPlace label.text then
      let name := sourceName? value
      if name.map s.path != some (s.path label.text) then
        throw (.ambiguous (name.getD "selected field"))
    return value
  | _ => if s.cursor.hasPlace label.text then .ok (s.cursor.placeExpr label) else .error .missing

def State.sourceFields (s : State) := s.shapes.shapeOf? (fun n => s.types[s.path n]?)

/-- A choice between two places cannot authorize a transfer. Leave its
    marker empty so the argument matcher requests an explicit move. -/
def operandMode (range : Option OperandRange) (marker : String) :=
  if range matches some (.fill _) then ""
  else if marker == "move" && (range matches some (.fields _ true)) then "" else marker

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

/-- Use the expression reader for typed literals. A named place is
    still read at dispatch, including a binding called true or false. -/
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

private def groupSource? (scope : Source.InputGroups) (range : Option OperandRange) :
    Option (String × Bool) := do
  let some (.fields x fallback) := range | none
  let root ← sourceName? x
  guard (scope.widths.contains root)
  return (root,fallback)

/-- Source qualifiers can differ at the two ends of a call. A relative
    field name denotes the same component inside the source group. -/
private def groupKey (scope : Source.InputGroups) (root : String) (path : List String) : String :=
  let key := ".".intercalate path
  if scope.members.contains (root ++ "." ++ key) then key
  else match path with
    | _ :: next :: tail => groupKey scope root (next :: tail)
    | _ => key

@[inline] def groupMembers (key : β → String) (supply : β → String → Except String α) :=
  selectOverrides key supply (fun label => .error s!"'{label.text}' is outside the forwarded range or out of order")

def constructorCall? (defaults : List (String × Int)) : Option Source.LogicalCall :=
  if defaults.isEmpty then none else some {defaults? := some defaults}

inductive ArgumentForm where
  | positional | named | forwarded

/-- An explicit range selects its source even when it has named overrides. -/
@[inline] def argumentForm [ForIn Id ρ α] (args : ρ) (term : α → Expr) : ArgumentForm := Id.run do
  let mut form := ArgumentForm.positional
  for arg in args do
    let e := term arg
    if (operandRange? e).isSome then return .forwarded
    if (namedArgument? e).isSome then form := .named
  return form

/-- Bind a positional prefix and an ordered named suffix. Only a declared
    literal can fill an omitted position. No lookup in the caller occurs. -/
def declaredOperands (kind : String) (site : Site) (defaults : List (String × Int))
    (fields : List β) (key : β → String) (args : List α)
    (expr : α → Expr) (unlabel : α → Expr → α) (literal : Expr → α) (label : String → String := id) :
    Except String (List α) := do
  let values := Std.HashMap.ofList defaults
  let named := fun a => (namedArgument? (expr a)).map fun (label,e) => (label, unlabel a e)
  namedSuffix kind fields (label ∘ key) args named fun f =>
    values[key f]?.map fun n => literal (defaultLiteral site n)

def constructorOperands (site : Site) (defaults : List (String × Int))
    (fields : List (String × String)) (args : List α)
    (expr : α → Expr) (unlabel : α → Expr → α) (literal : Expr → α) :
    Except String (List α) := do
  let form := argumentForm args expr
  if form matches .forwarded then return args
  if (form matches .positional) && (defaults.isEmpty || args.length ≥ fields.length) then return args
  declaredOperands "record field" site defaults fields Prod.fst args expr unlabel literal

def Callable.namedInputs (callee : Callable) (site : Site) (fields : List Source.Formal)
    (args : List α) (expr : α → Expr) (unlabel : α → Expr → α) (literal : Expr → α) :=
  let defaults := (callee.frame.logical.bind (·.defaults?)).getD []
  let names := inputLabels callee.frame.logical
  declaredOperands "input" site defaults fields (·.name) args expr unlabel literal (inputLabel names)

/-- A source group is a set of visible input places. Both call readers
    select those places by name before evaluating any explicit operands. -/
def groupArguments (scope : Source.InputGroups) (target : Option Source.LogicalCall) (args : List α) (fields : List β)
    (term : α → Expr) (setTerm : α → Expr → α) (place : Expr → String → α)
    (key : β → String) (mode : β → Expr → String) (lookup : Token → Option Expr)
    (completeFrame := false) : Except String (List α) := do
  if scope.widths.isEmpty then return args
  let range := fun a => operandRange? (term a)
  let group := fun a => groupSource? scope (range a)
  unless args.any (fun a => (group a).isSome) do return args
  let paths := Std.HashMap.ofList ((target.bind (·.inputPaths?)).getD [])
  let declared := (target.bind (·.defaults?)).getD []
  let defaults := Std.HashMap.ofList declared
  let named := fun a => namedArgument? (term a)
  let fixedGroups := completeFrame || (args.filter fun a => (range a).isSome).length > 1
  let width := fun a => if fixedGroups then (group a).bind (fun (r,_) => scope.widths[r]?) else none
  let mut fixed := 0
  let mut holes := 0
  for a in args do
    if (named a).isSome then continue
    if let some n := width a then fixed := fixed+n
    else if (range a).isSome then holes := holes+1
    else fixed := fixed+1
  if fixed > fields.length || holes > 1 then throw "input groups exceed the declared places"
  let gap := fields.length - fixed
  let mut pending := args
  let mut slots := fields
  let mut result := #[]
  for _ in args do
    let a::tail := pending | break
    if (named a).isSome then throw "a named operand must immediately follow an argument range"
    let (labels,rest) := if (range a).isSome then tail.span fun arg => (named arg).isSome else ([],tail)
    let n := if (range a).isSome then (width a).getD gap else 1
    if let some (root,fallback) := group a then
      let overrides := labels.filterMap fun attr => (named attr).map fun (label,e) => (label,setTerm attr e)
      let qualified := Std.HashSet.ofList (overrides.filterMap fun (label,_) =>
        if label.text.contains '.' then some label.text else none)
      let memberKey := fun f => Id.run do
        let path := paths.getD (key f) [key f]
        if !qualified.isEmpty then
          let full := ".".intercalate path
          if qualified.contains full then return full
        return groupKey scope root path
      let supply := fun f k => do
        let name := (term a).site.token k
        let path := root ++ "." ++ k
        let member := scope.members[path]?
        let localValue := if fallback then lookup name else none
        let e ← match member,localValue with
          | some r, some value =>
            if value.bareName?.any (·.text == r) then pure value
            else throw (ForwardError.message k (.ambiguous path))
          | some r, none => pure (.name (name.toSite.token r))
          | none, some value => pure value
          | none, none =>
            let some n := defaults[key f]?
              | throw s!"input group '{root}' has no member '{k}'"
            pure (defaultLiteral (term a).site n)
        return place e (operandMode (range a) (mode f e))
      let selected := slots.take n
      let finalGroup := holes == 0 && !(rest.any fun arg => (range arg).isSome)
      -- Immediately following labels first override this group. Once its
      -- width is fixed, later operands use ordinary named-suffix rules.
      let within := if finalGroup && gap != 0 && !labels.isEmpty then
        let keys := Std.HashSet.ofList (selected.map memberKey)
        overrides.takeWhile (fun (label,_) => keys.contains label.text)
      else overrides
      result ← groupMembers memberKey supply selected within result
      if finalGroup then
        let trailing := labels.drop within.length ++ rest
        if trailing.any (fun arg => (named arg).isSome) then
          let kind := if completeFrame then "frame place" else "input"
          let suffix ← declaredOperands kind (term a).site declared (slots.drop n) key
            trailing term setTerm (fun e => place e "") (inputLabel (inputLabels target))
          return result.toList ++ suffix
    else
      result := result.push a ++ labels.toArray
    pending := rest
    slots := slots.drop n
  return result.toList

private def FrameActual.groupTerm (site : Site) (a : FrameActual) : Expr :=
  let value := match a.value with
    | .place n => .name (site.token n)
    | .resident e => e
    | .window n i len => .window (.name (site.token n)) site i len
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
