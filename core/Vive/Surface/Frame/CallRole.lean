-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Parser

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

end Vive.Surface.Frame
