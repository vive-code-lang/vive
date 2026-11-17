-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Core.Check.PlaceOperands
import Vive.Core.Check.Arguments
import Vive.Core.Check.Continuation
import Vive.Core.ScalarInputs.WordActual
import Vive.Core.ByteLiterals

namespace Vive.Core.Check.Elaboration

/-- Slots and source labels have one allocator for each elaborated procedure.
    Instructions introduced by a call inherit the location of that call. -/
private structure Builder extends PlaceOperands.Builder where
  originalArity : Nat
  initializers : Array Line := #[]
  byteLiterals : Array Slot := #[]
  wordLiterals : Std.HashSet UInt64 := {}
  discards : Bool := false
  lines : Array Line := #[]
  calls : Std.TreeMap Nat (Op × Continuation) := {}

private def Builder.frame (b : Builder) (visible : Proc) : Proc :=
  if b.slots.size == b.originalArity then visible else
    {visible with locals := b.slots.extract visible.args.length b.slots.size |>.toList}

private def Builder.addLine (b : Builder) (line : Line) :=
  {b with lines := (b.lines ++ b.before).push line, before := #[]}

private def Builder.literal (b : Builder) (d : Proc) (line : Line) (token : String) : Result (Builder × String) := do
  if token.front == '"' then
    let (name,pool) := ByteLiterals.bind b.byteLiterals (← ByteLiterals.decode token) line.location
    if pool.size == b.byteLiterals.size then return (b,name)
    return ({b with slots := b.slots.push pool.back!, byteLiterals := pool}, name)
  let some n ← wordLiteral? token | return (b,token)
  let name := ScalarInputs.literalSlot n
  if b.wordLiterals.contains n then return (b,name)
  return ({b with slots := b.slots.push {name, ty := .word, location := some d.location}
                  wordLiterals := b.wordLiterals.insert n
                  initializers := b.initializers.push {location := d.location, words := ["set",name,toString n]}},name)

private inductive Operand where
  | discard
  | place (name : String) (slot : Nat) (window : Option CallWindow)
  deriving Inhabited

private def Operand.actual? : Operand → Option (Nat × Option CallWindow)
  | .discard => none | .place _ i w => some (i,w)

private def call (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d visible : Proc)
    (b : Builder) (line : Line) (pc : Nat) (spec : String) (rest : List String)
    (matchResults : Std.HashSet String) : Result Builder := do
  let (head,suffix) := rest.span fun s => s != "?" && s != "else" && s != "->"
  let edge ← Continuation.parse suffix
  let (name,spellings) ← nameArg spec
  let callee ← scope.resolve d.origin name
  let source := Vive.Source.Call.parse head
  let tokens ← source.bind name (ValueInputs.bindings d) callee.args.length
  let spelled ← line.resolvedCall.elim (spellings.mapM (parseTy d.params)) pure
  let mut b := b
  let mut boundNames : Array (Option String) := #[]
  for (token,formal) in tokens.zip callee.args do
    if token == "_" && !visible.slots.any (·.name == "_") then
      boundNames := boundNames.push none
    else
      let (state,token) ← b.literal d line token
      let (places,token) ← PlaceOperands.actual p.records d line state.toBuilder token (some formal)
        (callee.valueInputs.contains formal.name)
      b := {state with toBuilder := places}
      boundNames := boundNames.push (some token)
  let frame := b.frame visible
  let operands : List Operand ← boundNames.toList.zipIdx.mapM fun (actual,pos) => do
    let some n := actual | return .discard
    let (i,w) ← callActual frame n pos
    return .place n i w
  let types ← callTypes callee frame spelled (operands.map Operand.actual?)
  let mut names := #[]
  let mut actuals := #[]
  let mut drops : Array Line := #[]
  for ((operand,formal),pos) in (operands.zip callee.args).zipIdx do
    match operand with
    | .place n i w => names := names.push n; actuals := actuals.push (i,w)
    | .discard =>
      let ty := formal.ty.subst (callee.params.zip types)
      unless ty.isScalar && callee.isFreshSuccessResult formal do
        throw s!"cannot discard '{name}.{formal.name}': expected a vacant scalar returned only on success"
      let n := s!"unused result {pc}.{pos}"
      actuals := actuals.push (b.slots.size, none)
      b := {b with discards := true, slots := b.slots.push {name := n, ty, location := some line.location}}
      names := names.push n
      drops := drops.push {location := line.location, words := ["drop",n]}
  for n in tokens do
    if matchResults.contains n then
      let i ← b.index n
      let rename := fun root => (tokens.zip names.toList).lookup root |>.getD root
      let s := b.slots[i]!
      let slot := {s with origins := s.origins.map (·.map rename)}
      b := {b with slots := b.slots.set! i slot}
  let op ← resolveCall p methods (if drops.isEmpty then frame else b.frame visible) callee types actuals.toList
  let next := edge.success?.elim (some (pc+1)) (d.labels.lookup ·)
  let returning := (next.bind (d.body[·]?)).any fun l => l.words == ["return","ok"] || l.words == ["return","err"]
  let cleanup := !drops.isEmpty && !returning
  let emitted := if cleanup then edge.insertOnSuccess else edge
  let atCall := b.lines.size + b.before.size
  let line := {line with words := "call" :: spec :: (names.toList ++ source.grants ++ emitted.words)}
  b := {(b.addLine line) with calls := b.calls.insert atCall (op,emitted)}
  if cleanup then
    b := {b with lines := b.lines ++ drops}
    if let some dest := edge.success? then
      if next != some (pc+1) then b := b.addLine {location := line.location, words := ["jump",dest]}
  return b

structure Body where
  decl : Proc
  places : PlaceOperands.Plan := {}
  calls : Std.TreeMap Nat (Op × Continuation) := {}
  prelude : Nat := 0

def Body.callAt (body : Body) (pc : Nat) :=
  if pc < body.prelude then none else body.calls[pc-body.prelude]?

/-- Byte literals are read-only views. Value operands of byte operations
    use the same interned descriptor as call arguments. -/
private def byteLiteralOperands (line : Line) : List Nat :=
  let views := match line.words.head? with
    | some "bytes.len" | some "bytes.load" | some "bytes.read" | some "bytes.window" => [2]
    | some "bytes.equal" => [2,3]
    | _ => []
  views.filter fun i => line.words[i]?.any (·.startsWith "\"")

def prepare (p : Program) (scope : ProcedureScope) (methods : MethodTable) (d : Proc)
    (matchResults : Std.HashSet String) : Result Body := do
  unless d.body.any (fun l => l.words.head? == some "call" || PlaceOperands.relevant d l || !(byteLiteralOperands l).isEmpty) do return {decl := d}
  let visible := ValueInputs.bodyScope d
  let slots := visible.slots.toArray
  let mut b : Builder := {slots, originalArity := slots.size}
  let mut starts := #[]
  for h : pc in [:d.body.size] do
    let line := d.body[pc]
    starts := starts.push b.lines.size
    b ← problemAt line.location do
      if let "call" :: spec :: rest := line.words then
        return ← call p scope methods d visible b line pc spec rest matchResults
      let mut b := b
      let mut resolved := line
      for i in byteLiteralOperands line do
        let (updated,name) ← b.literal d line line.words[i]!
        b := updated
        resolved := {resolved with words := resolved.words.set i name}
      let (places,line) ← PlaceOperands.operation p.records d resolved b.toBuilder
      return ({b with toBuilder := places} : Builder).addLine line
  let reserved := fun (test : String → Bool) =>
    d.slots.any (test ·.name) || d.body.any (fun l => l.words.any test)
  if (!b.wordLiterals.isEmpty || !b.byteLiterals.isEmpty) && reserved ScalarInputs.isLiteralSlot then
    throw "reserved call literal name in procedure"
  if b.discards && reserved ("unused result ".isPrefixOf ·) then throw "reserved discarded result name in procedure"
  let labels := d.labels.map fun (label,pc) =>
    (label,b.initializers.size + starts[pc]?.getD (b.lines.size + (pc - d.body.size)))
  let decl := PlaceOperands.finish {d with labels} b.toBuilder matchResults (b.initializers ++ b.lines)
  return ⟨decl,b.plan,b.calls,b.initializers.size⟩

end Vive.Core.Check.Elaboration
