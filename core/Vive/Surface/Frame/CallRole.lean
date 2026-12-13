-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Float
import Vive.Surface.Frame.ConstructorShape
import Vive.Surface.Frame.Logical.Terminal
import Vive.Surface.Frame.State
import Vive.Surface.Frame.Operands

/-! Select an expression, a physical call or a forwarded result tuple.
    Direct tuple publication requires vacant destinations. -/
namespace Vive.Surface.Frame

/-- The anonymous return slot belongs only to the success exit. A named
    binding can receive the callee's partial result before refusal. -/
def refusalBinding? (dst : Option String) := dst.filter (· != anonymousResult)

/-- A failing window leaves the call's fresh slots vacant. A callee
    that enters and refuses may instead leave a partial result live. -/
def refusalDiscard (window : Bool) : String := if window then "clear" else "drop"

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

private structure CallShape where
  arity : Nat := 0
  bareRange? : Option Nat := none
  ranges : Nat := 0
  marked : Bool := false
  places : Bool := true
  labels : List String := []
  compound : Bool := false
  suffix : String := ""

private def CallShape.read (s : CallShape) (ts : Array Token) (i : Nat) (t : String) : CallShape :=
  match t with
  | "," => {s with arity := s.arity + 1}
  | "." | ")" | "]" => s
  | ":" =>
    -- A label can bind an explicit frame destination. Keep the logical
    -- input convention for named overrides after a range.
    let previous := ts[i-2]!.text
    let label := ["(",",","."].contains previous && !ts[i+1]?.any (·.text == ":")
    let labels := if label && previous != "." then ts[i-1]!.text :: s.labels else s.labels
    {s with compound := true, places := s.places && label, labels}
  | "[" | "if" | "in" => {s with compound := true}
  | ".." | "edit" | "move" | "&" =>
    -- A bare range occupies a whole operand. A mode precedes a place.
    let first := ["(",","].contains ts[i-1]!.text
    let last := ts[i+1]?.any fun n => n.text == ")" || n.text == ","
    if t == ".." then
      {s with ranges := s.ranges + 1, bareRange? := if first && last then some (s.arity - 1) else s.bareRange?}
    else {s with marked := s.marked || (first && !last), places := s.places && t != "&"}
  | _ => {s with places := s.places && (placeName t || t.front.isDigit || Core.ByteLiterals.quoted t)}

/-- Only top-level operands choose the call convention. A window's bounds
    and the arguments of a nested call have their own commas and modes. -/
private def callShape? (cursor : Cursor) : Option CallShape := Id.run do
  let ts := cursor.tokens
  let mut depth := 0
  let mut shape : CallShape := {}
  for i in [cursor.pos+1:ts.size] do
    let t := ts[i]!.text
    if t == ";" || t == "<eof>" then return none
    if depth == 0 then
      if t == "(" then
        depth := 1
        if !ts[i+1]?.any (·.text == ")") then shape := {shape with arity := 1}
      continue
    if depth == 1 then
      if t == "," && cursor.separatedMode (i-1) && ["(",",",":"].contains ts[i-2]!.text then
        shape := {shape with marked := true}
      else shape := shape.read ts i t
    if t == "(" || t == "[" then depth := depth+1
    else if t == ")" || t == "]" then
      depth := depth-1
      if depth == 0 then
        let suffix := (ts[i+1]?.map (·.text)).getD ""
        return some {shape with suffix}
  return none

/-- A vacant slot cannot be a logical input. Its label selects the
    frame even when the caller omits defaulted inputs. -/
def Callable.namesDestination (c : Callable) (labels : List String) : Bool :=
  !labels.isEmpty && c.frame.entry.any fun
    | .slot f => !f.live && labels.contains f.name
    | _ => false

/-- An outcome edge or a complete list of places selects a frame call.
    A logical call can forward inputs alongside computed operands. -/
def argumentRole (cursor : Cursor) (callee : Callable) (terminal : Bool) : CallRole := Id.run do
  let value := if terminal then CallRole.result else .expression
  let some shape := callShape? cursor | return value
  if ["else","->","either"].contains shape.suffix then return .frame
  if shape.suffix == "?" && callee.namesDestination shape.labels then return .frame
  let some before := shape.bareRange? | do
    unless shape.suffix == "?" && shape.places && shape.arity == callee.frame.entry.length do return value
    let frame := callee.frame.entry.all (fun f => f matches .slot _) &&
      callee.frame.entry.any (fun f => match f with | .slot formal => !formal.live | _ => false)
    return if frame then .frame else value
  if shape.marked then return value
  if !callee.logical then return .frame
  if !shape.places || shape.compound then return if evaluatesForwarded cursor then value else .frame
  unless (terminal || shape.suffix == "?") && callee.logicalGap before (shape.arity - 1 - before) terminal do return .frame
  unless shape.ranges == 1 do return value
  let some names := callee.directTupleNames? before cursor.hasPlace | return value
  return .tuple names

private def hasOneResult (c : Callable) :=
  if let some m := c.frame.logical then m.success.length == 1 else c.successResults.length == 1

private def builtinValue (shapes : RecordShapes) (calls : Callables) (target : String) :=
  Callables.reservedValue target || (Source.FloatIntrinsic.ofName? target).isSome ||
  (constructorType? shapes calls target none).isSome ||
  (Id.run (shapes.numericConstructor? (pure ∘ calls.contains) target)).isSome ||
  (shapes.bitConstructor? calls target).isSome

/-- A method can supply type arguments before its written operand list. -/
def writtenReceiverArguments (ts : Array Token) (i : Nat) : Bool :=
  let pos := if ts[i]?.any (·.text == "<") then (Parser.angleEnd ts (i+1) 1).getD i else i
  pos+1 < ts.size && Logical.Calls.writtenArguments ts[pos]! ts[pos+1]!

/-- Classify a statement by the resolved signature. A complete physical
    call keeps all of its operands. A final expression can fill one
    anonymous result through the same evaluation as a written return. -/
@[specialize] def callRole? [Monad m] (cursor : Cursor) (shapes : RecordShapes) (calls : Callables)
    (last? : Option Nat) (lookup : String → m (Option Callable)) (receiver : Token → m (Option Callable)) :
    m (Option CallRole) := do
  let ts := cursor.tokens
  let head := ts[cursor.pos]!
  let mut target := head.text
  let mut i := cursor.pos+1
  while i+1 < ts.size && ts[i]!.text == "." do
    target := target ++ "." ++ ts[i+1]!.text
    i := i+2
  unless i+1 < ts.size && ["(","<"].contains ts[i]!.text do return none
  let terminal := last?.any (Logical.Terminal.valueRow ts cursor.pos)
  if let some c ← lookup target then return some (argumentRole cursor c (terminal && hasOneResult c))
  if i > cursor.pos+1 && writtenReceiverArguments ts i then
    if let some c ← receiver {head with text := target} then
      return some (if terminal && hasOneResult c then .result else .expression)
  if terminal && builtinValue shapes calls target then return some .result
  return none

/-- Decide whether the forwarded tuple can use the caller's vacant places. -/
def CallRole.physical (role : CallRole) : Compile Bool := do
  let .tuple names := role | return role matches .frame
  let st ← get
  let (direct, vacantOutputs?) := directTuple st.singleVisit st.types (names.map st.path)
    st.vacantOutputs? fun used => VacantOutputs.scan used st.signature st.locals vacantLocal? st.lines (·.content)
  modify fun s => {s with vacantOutputs?}
  return direct

end Vive.Surface.Frame
