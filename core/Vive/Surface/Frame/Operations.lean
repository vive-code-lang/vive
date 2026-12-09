-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser
import Vive.Surface.Frame.PackedLayout
import Vive.Source.Selectors
import Vive.Surface.Frame.Range

namespace Vive.Surface.Frame

/-- Align the explicit prefix and suffix with the declaration. Only the
    fields between them need a synthesized operand. -/
def expandRangeM (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (middle : α → List β → Compile (List α)) : Compile (List α) := do
  match alignArguments args fields isRange with
  | .direct => return args
  | .invalid => problem site "expected one forwarded argument range within the declared places"
  | .gap before gap omitted after_ => return before ++ (← middle gap omitted) ++ after_

def expandRange (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (operand : α → β → α) : Compile (List α) :=
  expandRangeM site args fields isRange fun gap omitted => pure (omitted.map (operand gap))

def forwardPlaces (site : Token) (args fields : List α) (spelling : α → String) :=
  expandRange site args fields (fun arg => spelling arg == "..") (fun _ field => field)

private def missingPlace (key : String) := s!"no visible place '{key}' to forward"

private def requireVisible (site : Token) (key : String) : Compile Unit := do
  unless (← get).cursor.hasPlace key do problem site (missingPlace key)

def requireRole (site : Token) (key : String) (live : Bool) : Compile Unit :=
  if key == anonymousResult then problem site "supply the anonymous result positionally"
  else if live then requireVisible site key else pure ()

/-- The anonymous return slot belongs only to the success exit. A named
    binding can receive the callee's partial result before refusal. -/
def refusalBinding? (dst : Option String) := dst.filter (· != anonymousResult)

/-- A failing window leaves the call's fresh slots vacant. A callee
    that enters and refuses may instead leave a partial result live. -/
def refusalDiscard (window : Bool) : String := if window then "clear" else "drop"

/-- Physical forwarding can introduce vacant destinations in a logical fn.
    A live input must be visible even when an internal slot has its name. -/
def forwardActuals (site : Token) (args : List α) (fields : List (String × Bool))
    (spelling : α → String) (supply : String → α) : Compile (List α) :=
  expandRangeM site args fields (fun arg => spelling arg == "..") fun _ omitted =>
    omitted.mapM fun (key,live) => do
      requireRole site key (live || (← get).logical.isNone)
      return supply key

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
def suppliedOperand (s : State) (label : Token) : Option OperandRange → Except String Expr
  | some (.fill e) => .ok e
  | some (.fields parent fallback) => do
    let value := Expr.field parent label
    if fallback && s.cursor.hasPlace label.text then
      let name := sourceName? value
      if name.map s.path != some (s.path label.text) then
        let selected := name.getD "selected field"
        throw s!"ambiguous '{label.text}' between '{selected}' and local '{label.text}', supply a named operand"
    return value
  | _ => if s.cursor.hasPlace label.text then .ok (s.cursor.placeExpr label) else .error (missingPlace label.text)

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

/-- Only labels immediately following the range can override its positions. -/
def namedRange (site : Token) (args : List α) (fields : List β)
    (isRange : α → Bool) (named : α → Option (Token × α))
    (fill : α → List β → List (Token × α) → Compile (List α)) : Compile (List α) := do
  let mut positional := #[]
  let mut labels := #[]
  let mut afterRange := false
  for arg in args do
    if let some pair := named arg then
      unless afterRange do problem pair.1 "a named operand must immediately follow an argument range"
      labels := labels.push pair
    else
      afterRange := isRange arg
      positional := positional.push arg
  expandRangeM site positional.toList fields isRange fun gap omitted => fill gap omitted labels.toList

/-- Append operands in formal order. A matching override takes the place of
    the default, so its supply action is skipped. -/
@[specialize] def selectOverrides [Monad m] (key : β → String) (supply : β → String → m α)
    (extra : Token → m (Array α)) : List β → List (Token × α) → Array α → m (Array α)
  | [], [], out => pure out
  | [], (label,_)::_, _ => extra label
  | f::fs, labels, out =>
    let k := key f
    let named := match labels with
      | (label,value)::more => if label.text == k then some (value,more) else none
      | [] => none
    if let some (value,more) := named then
      selectOverrides key supply extra fs more (out.push value)
    else do
      let value ← supply f k
      selectOverrides key supply extra fs labels (out.push value)

def placeOverrides (omitted : List β) (overrides : List (Token × α))
    (key : β → String) (supply : β → Compile α) : Compile (List α) := do
  let extra := fun (label : Token) =>
    if omitted.any (fun field => key field == label.text) then
      problem label s!"'{label.text}': supply unique names in declaration order"
    else problem label s!"'{label.text}' is outside the forwarded range"
  return (← selectOverrides key (fun f _ => supply f) extra omitted overrides #[]).toList

def FrameActual.range (arg : FrameActual) := arg.value matches .place ".."
def FrameActual.named? (arg : FrameActual) := arg.label?.map fun label => (label,{arg with label? := none})

def forwardFrame (site : Token) (args : List FrameActual) (c : Callable) : Compile (List FrameActual) :=
  namedRange site args c.frame.formals FrameActual.range FrameActual.named? fun _ omitted overrides => do
    if !overrides.isEmpty && c.frame.entry.length != c.frame.formals.length then
      problem site "forward named places from an expanded frame"
    if let some (label,_) := overrides.find? (·.2.range) then
      problem label "expected one operand after the label"
    placeOverrides omitted overrides (·.name) fun field => do
      requireRole site field.name field.live
      return FrameActual.place field.name

def State.bufferWindows (s : State) :=
  s.calls.bufferWindows s.shapes (fun n => s.shapes.placeType? s.types (s.path n))

def hasBufferInputs (windows : Callables.BufferWindows) (c : Callable) :=
  c.frame.entry.any fun | .slot f => f.live && f.type.any windows.slice | _ => false

def FrameActual.lendBuffer (arg : FrameActual) (site : Site) (windows : Callables.BufferWindows)
    (f : Source.Formal) : FrameActual := Id.run do
  unless f.live do return arg
  let e ← match arg.value with
    | .window .. => return arg
    | .resident e => pure e
    | .place src => pure (.name (site.token src))
  let some cut@(.window base _ i n) := windows.cut? f.type e | return arg
  let value : CallOperand := match fieldPath base with
    | (.name k,fields) => .window (".".intercalate (k.text::fields)) i n
    | _ => .resident cut
  return {arg with value, mode? := arg.mode?.filter (·.text != "&")}

/-- Expand aliases after filling the frame so an implicit edit selects
    the same resident as its fully written path. -/
def frameResidents (site : Token) (args : List FrameActual) (c : Callable)
    (buffers : Callables.BufferWindows := {}) : Compile (List FrameActual) := do
  let args ← forwardFrame site args c
  let args := if hasBufferInputs buffers c && args.length == c.frame.formals.length then
      args.zipWith (fun a f => a.lendBuffer site.toSite buffers f) c.frame.formals else args
  let cursor := (← get).cursor
  if cursor.fieldNames.isEmpty then return args
  return args.map fun arg => Id.run do
    let .place name := arg.value | return arg
    let root :: fields := name.splitOn "." | return arg
    let some path := cursor.fieldNames[root]? | return arg
    if path.items.isEmpty then return arg
    let expr := path.expression (site.toSite.token root)
    let place := fields.foldl (fun e f => selectedField (cursor.values?.getD {}) e (site.toSite.token f)) expr
    return {arg with value := .resident place}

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

/-- Explicit ranges keep their own selection policy. With no range, supply
    a missing field only from its declaration. -/
def constructorOperands (site : Site) (defaults : List (String × Int))
    (fields : List (String × String)) (args : List α)
    (expr : α → Expr) (unlabel : α → Expr → α) (literal : Expr → α) :
    Except String (List α) := do
  if defaults.isEmpty && !args.any (fun a => (namedArgument? (expr a)).isSome) then return args
  if args.any fun a => (operandRange? (expr a)).isSome then return args
  let (front, rest) := args.span fun a => (namedArgument? (expr a)).isNone
  if front.length ≥ fields.length then return args
  let labels ← rest.mapM fun a => do
    let some (label, value) := namedArgument? (expr a)
      | throw "a positional operand follows a named field"
    return (label, unlabel a value)
  let values := Std.HashMap.ofList defaults
  let supply := fun (_ : String × String) (key : String) => do
    let some n := values[key]? | throw s!"missing required record field '{key}'"
    return literal (defaultLiteral site n)
  return (← groupMembers Prod.fst supply (fields.drop front.length) labels front.toArray).toList

/-- A source group is a set of visible input places. Both call readers
    select those places by name before evaluating any explicit operands. -/
def groupArguments (scope : Source.InputGroups) (target : Option Source.LogicalCall) (args : List α) (fields : List β)
    (term : α → Expr) (setTerm : α → Expr → α) (place : Expr → String → α)
    (key : β → String) (mode : β → Expr → String) (lookup : Token → Option Expr) : Except String (List α) := do
  if scope.widths.isEmpty then return args
  let range := fun a => operandRange? (term a)
  let group := fun a => groupSource? scope (range a)
  unless args.any (fun a => (group a).isSome) do return args
  let paths := Std.HashMap.ofList ((target.bind (·.inputPaths?)).getD [])
  let defaults := Std.HashMap.ofList ((target.bind (·.defaults?)).getD [])
  let named := fun a => namedArgument? (term a)
  let several := (args.filter fun a => (range a).isSome).length > 1
  let width := fun a => if several then (group a).bind (fun (r,_) => scope.widths[r]?) else none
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
      let memberKey := fun f => groupKey scope root (paths.getD (key f) [key f])
      let supply := fun f k => do
        let name := (term a).site.token k
        let path := root ++ "." ++ k
        let member := scope.members[path]?
        let localValue := if fallback then lookup name else none
        let e ← match member,localValue with
          | some r, some value =>
            if value.bareName?.any (·.text == r) then pure value
            else throw s!"ambiguous '{k}' between '{path}' and local '{k}', supply a named operand"
          | some r, none => pure (.name (name.toSite.token r))
          | none, some value => pure value
          | none, none =>
            let some n := defaults[key f]?
              | throw s!"input group '{root}' has no member '{k}'"
            pure (defaultLiteral (term a).site n)
        return place e (operandMode (range a) (mode f e))
      result ← groupMembers memberKey supply (slots.take n) overrides result
    else
      result := result.push a ++ labels.toArray
    pending := rest
    slots := slots.drop n
  return result.toList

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
    placeOverrides omitted overrides key fun field => do
      let label := gap.site.token (key field)
      match suppliedOperand (← get) label (select (key field)) with
      | .error reason => problem label reason
      | .ok value =>
        let requested := mode field value
        let marker := operandMode range requested
        let value := filledValue value (byValue field) requested
        return if marker.isEmpty then value else .unary (gap.site.token marker) value

/-- Only a final bare range on a propagated statement asks for named outputs. -/
def forwardsTuple : Expr → Bool
  | .propagate _ (.call _ args) => args.back?.any fun arg =>
      (operandRange? arg matches some .scope)
  | _ => false

/-- A single result already has its own expression and discard behavior. -/
def Callable.tupleNames? (c : Callable) : Option (List String) := do
  let names := (← c.frame.logical).success
  guard <| names.length >= 2 && names.all placeName
  return names

/-- Direct tuple forwarding needs every input in the gap as a place.
    A missing defaulted input instead uses the logical operand binder. -/
def Callable.directTupleNames? (c : Callable) (before : Nat) (visible : String → Bool) : Option (List String) := do
  let names ← c.tupleNames?
  if let some defaults := c.frame.logical.bind (·.defaults?) then
    let supplied := before - (c.inputs.length - defaults.length)
    guard ((defaults.drop supplied).all fun (key,_) => visible key)
  return names

/-- Places and literals can participate in full-frame forwarding. Modes
    and computations instead forward the logical inputs of the call. -/
def evaluatesInput : Expr → Bool
  | .name .. | .literal .. | .boolean .. => false
  | .field root _ | .window root .. => evaluatesInput root
  | .call t _ => t.text != "group"
  | _ => true

/-- A range supplies the modes inside it. A trailing range can also
    bind a tuple if it contains all the vacant places and each one is
    a named success result. Explicit frame destinations and unmarked
    edits or transfers outside the range retain their frame semantics. -/
def Callable.logicalGap (c : Callable) (before after : Nat) (terminal := false) : Bool :=
  c.frame.logical.any fun m =>
    let stop := c.frame.entry.length - after
    let names := if terminal then some m.success else if after == 0 then c.tupleNames? else none
    let results := Std.HashSet.ofList (names.getD [])
    ((m.success.isEmpty && m.failure.isEmpty) || names.isSome) && c.frame.entry.zipIdx.all fun (entry,i) =>
      let inside := before ≤ i && i < stop
      match entry with
      | .slot f =>
        if f.live then !results.contains f.name && (inside || (c.mode f).argument.isEmpty)
        else inside && results.contains f.name
      | _ => false

/-- A previous call followed by an unconditional return on success,
    propagating refusal out of the procedure, cannot reach a later site. -/
private def exits (words : List String) (next : Option Source.Instruction) : Bool :=
  words.head? == some "call" && !(words.contains "->" || words.contains "else") &&
    (next matches some (.text ["return", _]))

private def vacantLocal? (decl : String) : Option String :=
  if decl.contains '=' then none else some (decl.splitOn ":").head!

def VacantOutputs.scan (saved : Option VacantOutputs) (sig : Source.Signature)
    (locals : Array β) (emptySlot? : β → Option String)
    (body : Array α) (view : α → Source.Instruction) : VacantOutputs := Id.run do
  let previous : VacantOutputs := match saved with
    | some p => p
    | none => {names := Std.HashSet.ofList (sig.formals.filterMap fun f => if f.live then none else some f.name)}
  let mut names := previous.names
  for i in [previous.locals:locals.size] do
    if let some name := locals[i]?.bind emptySlot? then names := names.insert name
  for i in [previous.through:body.size] do
    if names.isEmpty then break
    let some line := body[i]? | break
    let op := view line
    let words := op.words
    if exits words (body[i+1]?.map view) then continue
    if let .invoke call := op then
      if call.binding.operands.isNone then
        names := {}
        break
    for n in words do names := names.erase (n.splitOn ".").head!
  return ⟨locals.size,body.size,names⟩

/-- Each result binding creates at most one slot after input evaluation.
    If all the slots are new, none aliases an input. On a backedge these
    scalars can be cleared when no handler observes their previous values. -/
def freshScalarTuple (outputs : List Source.Formal) (places : List String) (newSlots : Nat)
    (scalar : Source.Formal → Bool) : Bool :=
  places.length >= 2 && newSlots == places.length && Vive.allDistinct places &&
    outputs.all fun f => !f.live && scalar f

/-- Only new places and untouched vacant scalars or owners can take
    the physical call. A nested field or capture has its own owner. -/
def directTuple (known : Bool) (ty : Std.HashMap String String) (names : List String)
    (prior : Option VacantOutputs) (scan : Option VacantOutputs → VacantOutputs) :
    Bool × Option VacantOutputs := Id.run do
  unless known && names.all placeName && Vive.allDistinct names do return (false,prior)
  let existing := names.filter ty.contains
  if existing.isEmpty then return (true,prior)
  let used := scan prior
  return (existing.all used.names.contains, some used)

private def evaluatesForwarded (cursor : Cursor) : Bool :=
  match Surface.expression 1 cursor with
  | .ok (.call _ args) _ | .ok (.propagate _ (.call _ args)) _ => args.any evaluatesInput
  | _ => false

inductive CallRole where
  | frame
  | tuple (names : List String)
  | expression
  | result

/-- An outcome edge or a complete list of places selects a frame call.
    A logical call can forward inputs alongside computed operands. -/
def argumentRole (cursor : Cursor) (callee : Callable) (terminal : Bool) : CallRole := Id.run do
  let value := if terminal then CallRole.result else .expression
  let ts := cursor.tokens
  let mut i := cursor.pos + 1
  while ts[i]?.any (fun t => t.text != "(" && t.text != ";" && t.text != "<eof>") do i := i+1
  unless ts[i]?.any (·.text == "(") do return value
  let mut depth := 1
  i := i+1
  let mut count := if ts[i]?.any (·.text == ")") then 0 else 1
  let mut places := true
  let mut compound := false
  let mut ranges := 0
  let mut forwarded := none
  let mut mode := false
  while i < ts.size do
    let t := ts[i]!.text
    if t == ".." && depth == 1 then ranges := ranges + 1
    if t == ".." && depth == 1 && ["(",","].contains ts[i-1]!.text &&
        ts[i+1]?.any (fun n => n.text == ")" || n.text == ",") then forwarded := some (count-1)
    if depth == 1 && ["(",","].contains ts[i-1]!.text && ["edit","move","&"].contains t &&
        !ts[i+1]?.any (fun n => n.text == ")" || n.text == ",") then mode := true
    if t == "," && depth == 1 then count := count+1
    if depth == 1 && ["[","if","in"].contains t then compound := true
    if depth == 1 && !([",",".","..","[","]",")"].contains t || placeName t ||
        t.front.isDigit || t.startsWith "\"") then places := false
    if ["(","["].contains t then depth := depth+1
    if [")","]"].contains t then
      depth := depth-1
      if depth == 0 then
        let suffix := ts[i+1]?.map (·.text)
        if suffix.any (fun n => ["else","->","either"].contains n) then return .frame
        if let some before := forwarded then
          if mode then return value
          if !callee.logical then return .frame
          if places && !compound then
            unless (terminal || suffix == some "?") && callee.logicalGap before (count-1-before) terminal do return .frame
            unless ranges == 1 do return value
            let some names := callee.directTupleNames? before cursor.hasPlace | return value
            return .tuple names
          return if evaluatesForwarded cursor then value else .frame
        if suffix != some "?" || !places || count != callee.frame.entry.length then return value
        let frame := callee.frame.entry.all (fun f => f matches .slot _) &&
          callee.frame.entry.any (fun f => match f with | .slot formal => !formal.live | _ => false)
        return if frame then .frame else value
    if t == ";" || t == "<eof>" then return value
    i := i+1
  return value

/-- Decide whether the forwarded tuple can use the caller's vacant places. -/
def CallRole.physical (role : CallRole) : Compile Bool := do
  let .tuple names := role | return role matches .frame
  let st ← get
  let (direct, vacantOutputs?) := directTuple st.singleVisit st.types (names.map st.path)
    st.vacantOutputs? fun used => VacantOutputs.scan used st.signature st.locals vacantLocal? st.lines (·.content)
  modify fun s => {s with vacantOutputs?}
  return direct

/-- A joined operand may start with a private root and still name a field
    or index. Only the complete simple name can introduce a slot. -/
def simpleDestination (dst : String) : Bool :=
  Identifier.valid dst || (privateName dst &&
    (dst.toSubstring.drop privateStem.length).all (fun c => c.isAlphanum || c == '_'))

/-- Number of implicit word destinations in the logical operation spelling. -/
def wordResults : String → Nat
  | "divmod" => 2
  | "set" | "shl" | "shr" | "clz" | "ctz" | "sext" | "sar" | "mulhi"
  | "bytes.load" | "bytes.read" | "span.load"
  | "view.len" | "array.len" | "bytes.len" | "span.len" | "slots.len" | "buffer.len" | "slice.len" | "owner.len"
  | "slots.capacity" | "buffer.capacity" | "slice.equal" => 1
  | op => if (Source.LayoutQuery.fromOp? op).isSome || op.startsWith "select." || (Core.IR.LaneOp.parse? op).isSome then 1 else 0

/-- A nested physical call can initialize a place assigned later on a
    different edge. Index assignment targets once on the first such call.
    Only the normalized statement heads matter, never RHS expressions. -/
private def assignmentTargets (tokens : Array Token) : Std.HashSet String := Id.run do
  let mut names := {}
  let token := fun (i : Nat) => (tokens[i]?.map Token.text).getD ""
  for i in [1:tokens.size] do
    let head := token i
    if head == "=" then
      let mut j := i-1
      repeat
        let annotation := token (j-1) == ":" && tokens[j-1]!.line == tokens[j]!.line
        if !placeName (token j) || [".","let"].contains (token (j-1)) || annotation then break
        names := names.insert (token j)
        if j < 2 || token (j-1) != "," then break
        j := j-2
    if !["{","}",";",":"].contains (token (i-1)) then continue
    if head == "for" then
      let j := if token (i+2) == "," then i+3 else i+1
      if token j == "set" && token (j+1) != "in" && token (j+2) == "in" then
        names := names.insert (symbolText tokens[j+1]!)
    if head == "read" && token (i+2) == "[" then
      let mut j := i+3
      let mut depth := 1
      while j < tokens.size && token j != ";" do
        if token j == "[" then depth := depth+1
        if token j == "]" then depth := depth-1
        if depth == 0 && ["(",","].contains (token (j-1)) then names := names.insert (token j)
        j := j+1
    let dotted := token (i+1) == "."
    let pos := if dotted then i+3 else i+1
    if token pos == "(" then
      let op := if dotted then head ++ "." ++ token (i+2) else head
      for j in [:wordResults op] do names := names.insert (token (pos+1+2*j))
  return names

private def bindOutput (name : Token) (ty : String) (callResult := false) : Compile String := do
  if !(← get).nested then return ← declare name ty
  let targets ← match (← get).assignmentTargets with
    | some names => pure names
    | none => do
      let names := assignmentTargets (← get).cursor.tokens
      modify fun s => {s with assignmentTargets := some names}
      pure names
  let before := (← get).locals.size
  let slot ← if targets.contains name.text then bindLocal name ty else declare name ty
  if callResult && (← get).locals.size != before then beginResult name.toSite slot ty
  return slot

/-- Implicit destinations can reuse lexical places, but never a temporary
    whose physical name happens to match a formal or a field. -/
def visiblePlace? (key : String) : Compile (Option String) := do
  unless (← get).cursor.hasPlace key do return none
  return some (← resolve key)

private def needsPlace (key : String) : Compile Bool := do
  unless simpleDestination key do return false
  let some dst ← visiblePlace? key | return true
  return (← placeType dst).isNone

private def needsDeclaration (f : Source.Formal) (n : String) : Compile Bool := do
  if f.live || n == "_" then return false
  needsPlace n

/-- A fresh destination receives the shape selected by the operation.
    The checked operation still establishes permission and loan origin. -/
inductive ResultShape where
  | range | slice | copy | item | loan | cell | buffer | payload (tag : String)

def ResultShape.operands? (op : String) (args : List String) : Option (ResultShape × List String × String) :=
  match op, args with
  | "view.open", [dst,src,_,_] => some (.range,[dst],src)
  | "slice.open", [dst,src,_,_] => some (.slice,[dst],src)
  | "dup", [dst,src] => some (.copy,[dst],src)
  | "cell.from_buffer", [dst,src] => some (.cell,[dst],src)
  | "buffer.from_cell", [dst,src] => some (.buffer,[dst],src)
  | "slots.take", [src,_,dst] | "buffer.take", [src,dst] | "cell.take", [src,dst] => some (.item,[dst],src)
  | "slots.borrow", [dst,src,_] | "buffer.borrow", [dst,src,_]
  | "cell.borrow", [dst,src,_] | "cell.borrow", [dst,src] => some (.loan,[dst],src)
  | "case", src :: tag :: dst :: rest => some (.payload tag,dst :: rest,src)
  | _, _ => none

def ResultShape.types? (shape : ResultShape) (calls : Callables) (records : RecordShapes)
    (parent : Option String) : Option (List String) := do
  let spelling ← parent
  let ty ← calls.storageType? spelling
  match shape with
  | .range =>
    guard (ty matches .view ..)
    return [(spelling.splitOn "@").head!]
  | .slice => return [(Core.Ty.slice (← ty.sliceElement?)).spelling]
  | .copy => return [ty.referent.spelling]
  | .cell =>
    let .buf elem := ty | none
    return [(Core.Ty.cell elem).spelling]
  | .buffer =>
    let .cell elem := ty | none
    return [(Core.Ty.buf elem).spelling]
  | .item | .loan =>
    let elem ← match ty.referent with
      | .buf e | .slots e | .cell e => some e
      | _ => none
    return [(if shape matches .loan then .ref elem else elem : Core.Ty).spelling]
  | .payload tag =>
    let (value, shared) ← records.variant? spelling
    let fields ← (records.fields value (some tag)).toOption
    return fields.map fun (_,t) => records.caseType value shared t

def Callables.residentType? (calls : Callables) (ty : String) : Option String := do
  match ← calls.storageType? ty with
  | .array _ elem | .buf elem | .slots elem | .cell elem | .view true elem | .named "mutslice" [elem] =>
    return elem.spelling
  | _ => none

abbrev PlaceIndices := Std.TreeMap String PlaceIndex

/-- Header selection precedes lexical resolution. Resolve a named
    coordinate with the same aliases available to a local expression. -/
def placeCoordinate (c : Cursor) : Expr → Expr
  | .name t => c.placeExpr t
  | e => e

/-- Sibling bindings share a snapshot of each named coordinate until
    another expression can edit the word. -/
def PlaceBinding.capture [Monad m] (b : PlaceBinding) (seen : PlaceIndices)
    (physical : String → String) (save : Expr → m PlaceIndex) : m (List PlaceIndex × PlaceIndices) := do
  let mut seen := seen
  let mut indices := #[]
  for (position,_) in b.items do
    if mayEdit position then seen := {}
    let key? := position.bareName?.map (physical ·.text)
    if let some idx := key?.bind (fun k => seen[k]?) then indices := indices.push idx
    else
      let idx ← save position
      if let some k := key? then seen := seen.insert k idx
      indices := indices.push idx
  return (indices.toList,seen)

private def placeLayout? (calls : Callables) (ty key : String) : Option String := do
  guard (calls.byteProperty key)
  let source ← calls.storageType? ty
  let role ← calls.byteSelection? source key
  return (← role.view? false).spelling

private def cellPayload (p : NamedPlace) (ty : String) : NamedPlace :=
  {p with ty, items := p.items ++ [(.literal 0,[])]}

private def selectFields (calls : Callables) (shapes : RecordShapes) (start : NamedPlace)
    (written : List String) : Except String NamedPlace := do
  let mut path := start
  for name in written do
    if let some elem := shapes.payload? path.ty (.field name) then
      path := cellPayload path elem
    let step := (shapes.selected? path.ty name).toList ++ [name]
    let ty ← shapes.projectWith (placeLayout? calls) path.ty step
    path := path.append step ty
  return path

private def PlaceBinding.spelling (b : PlaceBinding) : String :=
  b.items.foldl (fun path (i,fields) =>
    let position := match i with
      | .name t => t.text
      | .literal _ n => toString n
      | _ => "..."
    ".".intercalate ((path ++ "[" ++ position ++ "]") :: fields)) b.path

/-- Resolve the root and its type without reading an element. Aliases of
    a selected item inherit its fixed selectors, including in a closure. -/
def PlaceBinding.resolve (b : PlaceBinding) (calls : Callables) (shapes : RecordShapes)
    (types : Std.HashMap String String) (aliases : NamedPlaces) (base : String)
    (indices : List PlaceIndex) (cells : Option Core.PackedFormat := none) : Except String (List (Token × NamedPlace)) := do
  let mut path ← if let some prior := aliases[b.target.text]?.filter (!·.items.isEmpty) then do
      selectFields calls shapes prior (b.path.splitOn ".").tail!
    else do
      let root :: fields := base.splitOn "." | throw "expected a typed place"
      let some ty := types[root]? | throw s!"unknown place '{b.target.text}'"
      match shapes.projectWith (placeLayout? calls) ty fields with
      | .ok ty => pure (⟨ty,root,fields,[]⟩ : NamedPlace)
      | .error _ =>
        let .ok path := selectFields calls shapes ⟨ty,root,[],[]⟩ fields | throw s!"unknown field '{b.path}'"
        pure path
  if let some fmt := cells then
    let ty := (Core.Ty.packedBytes false fmt).spelling
    path := path.append [ty] ty
  for idx in indices, (_,fields) in b.items do
    let elem ← match shapes.indexed? path.ty with
      | some (_,elem) => pure elem
      | none =>
        let some ty := (calls.storageType? path.ty).filter Core.Ty.isByteView
          | throw s!"expected indexed storage, found '{path.ty}'"
        pure (ty.packedFormat?.elim "word" fun fmt => (PackedLayout.ofFormat fmt).valueType)
    path ← selectFields calls shapes {path with ty := elem,items := path.items ++ [(idx,[])]} fields
  match b.names with
  | .alias name => return [(name,path)]
  | .fields [] | .remaining _ =>
    if let some ("cell",elem) := shapes.indexed? path.ty then
      if (shapes.fields elem).isOk then path := cellPayload path elem
    let record := ((calls.storageType? path.ty).map (·.referent.spelling)).getD path.ty
    let bound := if let .remaining names := b.names then names else {}
    return (← shapes.fields record).filterMap fun (field,ty) =>
      if bound.contains field then none else some (b.target.toSite.token field,path.append [field] ty)
  | .fields fields =>
    fields.mapM fun field => do
      let .ok selected := selectFields calls shapes path [field] | throw s!"unknown field '{b.spelling}.{field}'"
      return (b.target.toSite.token field,selected)

/-- The resident has no named actual. Use the store's element type to
    infer a generic output just as a regular input type would. -/
def Callables.residentEvidence (calls : Callables) (callee : Callable)
    (store : Option String) : Array (Source.Formal × String) := Id.run do
  let some ty := store | return #[]
  if callee.typeParams.isEmpty then return #[]
  let some resident := callee.frame.formals.head? | return #[]
  let some elem := calls.residentType? ty | return #[]
  return #[(resident,elem)]

/-- Core infers the concrete call once the caller's slots are known. Surface
    only needs a substitution to declare a missing generic destination. -/
private def inferOutputStorage (c : Callable) (formals : List Source.Formal)
    (actuals : List String) (store : Option String) : Compile Callable := do
  if c.typeParams.isEmpty then return c
  let args := formals.zip actuals
  let needed ← args.anyM fun (f,n) => do
    unless ← needsDeclaration f n do return false
    let ty := (f.type <|> c.frame.resultType f.name).getD "word"
    return needsTypeArgument c.typeParams (ty.splitOn "@").head!
  unless needed do return c
  let mut evidence := (← get).calls.residentEvidence c (← store.mapM nameType).join
  for (f,n) in args do
    if let some ty := (← nameType n) <|> (← get).placeTypes.named[n]? then
      evidence := evidence.push (f,ty)
  liftM ((← get).calls.inferStorage c evidence)

/-- A field passed as a whole input has its own formal position. Strip
    that actual's prefix before checking any deeper projection. -/
def permitActual (args : List String) (item : String) : Except String Core.Effects.Permit := do
  if let [label,path] := item.splitOn "@" then
    for (actual,i) in args.zipIdx do
      if actual.contains '.' && (path == actual || path.startsWith (actual ++ ".")) then
        return ← Core.Effects.parsePermit args (label ++ "@" ++ toString i ++ path.drop actual.length)
  Core.Effects.parsePermit args item

def resolveOperands (words : List String) : Compile (List String) :=
  let targets := Source.Targets.indices words
  let op := words.headD ""
  words.zipIdx.mapM fun (w, i) =>
    if i == 0 || targets.contains i || Source.selector op i then pure w else resolveArgument w

def integerInto (site : Site) (promotion : Option Core.IntDomain) (dst src : String) : Compile Unit := do
  if promotion.any (·.unrestricted) then emit site ["int.bits",dst,src]
  else emit site ["int.cast",dst,src,"?"]

def promoteInteger (site : Site) (src ty : String) (domain : Core.IntDomain) : Compile String := do
  let out ← freshSlot ty
  integerInto site (some domain) out src
  return out

def widenFrameInputs (site : Site) (c : Callable) (args : List String) : Compile (List String) := do
  c.widenInputs (← get).shapes args nameType fun x ty d => do
    promoteInteger site (← resolve x) ty d

/-- Use the instantiated layout for a named result on either edge. -/
def declareCallOutputs (start : Token) (c : Callable) (formals : List Source.Formal)
    (actuals : List String) : Compile Unit := do
  for (f,n) in formals.zip actuals do
    if ← needsDeclaration f n then
      let spelling := f.type <|> c.frame.resultType f.name
      let ty := spelling.getD "word"
      let ty ← if needsTypeArgument c.typeParams (ty.splitOn "@").head! then
        ((← get).placeTypes.named[n]?).elim
          (problem start s!"declare '{n}' or supply the call's type arguments") pure
        else pure ty
      let actual ← if ty.contains '@' then
          formals.zip actuals |>.mapM fun (formal,arg) => do return (formal.name,← resolveArgument arg)
        else pure []
      let place := (← get).calls.resultPlace ty fun root => (actual.lookup root).getD root
      discard <| bindOutput (start.toSite.token n) place.ty true

/-- An editor's first formal comes from the indexed store. The remaining
    places use the same forwarding and output inference as an ordinary call. -/
private def callPlaces (start : Token) (target : String) (args : List String)
    (store : Option String := none) : Compile (List String) := do
  let named := args.contains ".."
  let logical := (← get).logical.isSome
  unless named || logical do return args
  let some c ← lookupCall (start.toSite.token target)
    | if named then problem start s!"unknown signature for {target}" else pure args
  let skip := if store.isSome then 1 else 0
  let expanded := c.frame.entry.length == c.frame.formals.length
  let formals := c.frame.formals.drop skip
  if named && !expanded then problem start "forward named places from an expanded frame"
  let actuals ← if named then forwardActuals start args (formals.map fun f => (f.name,f.live)) id id else pure args
  if expanded && logical then
    let layout ← inferOutputStorage c formals actuals store
    let values ← if store.isNone then widenFrameInputs start.toSite c actuals else pure actuals
    declareCallOutputs start layout (layout.frame.formals.drop skip) actuals
    return values
  return actuals

inductive CallArguments where
  | places (args : List String)
  | editor (operation : List String)

private def singleOperation (callArgs : Token → Compile CallArguments) (worker := false) : Compile (Site × List String) := do
  let start ← peek
  let isolated ← if !worker && placeName (← peekAt 1).text then accept "isolated" else pure false
  let limit ← if !worker && start.text == "permit" && (← peekAt 1).text == "[" then do
      discard take
      expect "["
      let items ← if (← peek).text == "]" then pure "" else wordsUntil ["]"]
      expect "]"
      pure (some (if items.isEmpty then [] else items.splitOn ","))
    else pure none
  let explicit ← accept "invoke"
  let op ← callTarget (← wordsUntil ["("])
  let invoke := worker || isolated || limit.isSome || explicit || ((← get).logical.isSome && (← hasCall (Source.Targets.name op)))
  if invoke then
    let binding ← if (← get).logical.isSome then callArgs (start.toSite.token op)
      else CallArguments.places <$> arguments
    match binding with
    | .editor operation =>
      if worker || isolated || limit.isSome then
        problem start "an indexed edit requires an ordinary call"
      return (start.toSite,operation)
    | .places args =>
      let raw ← callPlaces start op args
      let kind ← if let some limit := limit then
          let permits ← match limit.mapM (permitActual raw) with
            | .ok ps => pure ps
            | .error why => problem start why
          pure (Core.Effects.callSpelling permits)
        else pure (if isolated then "call.isolated" else "call")
      return (start.toSite, ← resolveOperands (kind :: op :: raw))
  let args ← arguments
  if (← get).logical.isSome then
    if let some (shape,dsts,src) := ResultShape.operands? op args then
      if ← dsts.anyM needsPlace then
        if let some types := shape.types? (← get).calls (← get).shapes (← nameType src) then
          for (dst,ty) in dsts.zip types do
            if ← needsPlace dst then discard <| bindOutput (start.toSite.token dst) ((← get).placeTypes.named.getD dst ty)
    for dst in args.take (wordResults op) do
      if simpleDestination dst && !(← get).cursor.hasPlace dst then
        discard <| bindLocal (start.toSite.token dst) "word"
  let raw ← if (Source.LayoutQuery.fromOp? op).isSome then do
      pure ((← get).calls.nominals.layoutOperands args)
    else if op == "edit.call" then do
      let handler :: store :: index :: rest := args
        | problem start "edit.call requires a handler, store and index"
      let places ← callPlaces start (← callTarget handler) rest (some store)
      pure (handler :: store :: index :: places)
    else if ["pack","unpack"].contains op && (args.contains ".." ||
        (op == "unpack" && (← get).logical.isSome)) then do
      let record :: parts := args | problem start "expected a record place"
      let shapes := (← get).shapes
      let ty ← nameType record
      let fields ← if parts.contains ".." then do
        let some ty := ty | problem start "forwarding requires a typed record place"
        some <$> liftM (shapes.fields ty)
        else pure (ty.bind fun t => (shapes.fields t).toOption)
      if let some fields := fields then
        let names ← forwardActuals start parts (fields.map fun f => (f.1,op == "pack")) id id
        if op == "unpack" && (← get).logical.isSome then
          for (n,(_,ty)) in names.zip fields do
            if ← needsPlace n then discard <| bindOutput (start.toSite.token n) ty
        pure (record :: names)
      else pure args
    else pure args
  let hasScope := !(← get).calls.localTargets.isEmpty || (← get).logical.any (!·.qualifier.isEmpty)
  let words ← if hasScope then Source.Targets.mapM (op :: raw) callTarget
    else pure (op :: raw)
  return (start.toSite, ← resolveOperands words)

/-- Read inputs are snapshots. Core sees the original storage of every
    edited or consumed place, including implicit closure arguments. -/
private def workerArgument (site : Site) (mode : CallMode) (x : String)
    (declared : Option String := none) : Compile String := do
  captureUse x mode
  unless mode == .read || mode == .value do return x
  let some ty := (← get).types[x]? <|> declared | return x
  let some scalar := (← get).shapes.scalar? ty | return x
  let tmp ← freshSlot ty
  emit site [if scalar == .word then "set" else "dup",tmp,x]
  return tmp

private def workerCall (callArgs : Token → Compile CallArguments) : Compile (List String) := do
  let (site,words) ← singleOperation callArgs true
  let _ :: target :: args := words | return words.drop 1
  let some c ← lookupCall (site.token target) | return target :: args
  let fs := c.frame.formals
  unless fs.length == args.length do return target :: args
  let actuals ← (fs.zip args).mapM fun (f,x) => workerArgument site (c.mode f) x f.type
  let some closure := (← get).localCalls[target]? | return target :: actuals
  let hidden ← closure.actuals.mapM fun (x,mode) => workerArgument site mode x
  return closure.target :: actuals ++ hidden

def operationHead (callArgs : Token → Compile CallArguments := fun _ => CallArguments.places <$> arguments) : Compile (Site × List String) := do
  if (← peek).text != "parallel" || (← peekAt 1).text == "(" then return ← singleOperation callArgs
  let site := (← take).toSite
  let left ← workerCall callArgs
  expect "|"
  let right ← workerCall callArgs
  return (site,"parallel" :: left ++ ["|"] ++ right)

/-- The binary form groups joined refusals and untouched launch refusal.
    Core still checks the complete incoming frame on each of these edges. -/
def emitBranch (site : Site) (words : List String) (yes no : String) : Compile Unit :=
  emit site (words ++ ["->",yes,no] ++ (if words.head? == some "parallel" then [no,no,no] else []))

end Vive.Surface.Frame
