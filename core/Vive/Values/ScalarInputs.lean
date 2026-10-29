import Vive.Values.LiteralTable
import Vive.Values.ByteLiterals
import Vive.Values.FieldProjection
import Vive.Values.SourceScope
import Vive.Values.ScalarInputs.Preservation
import Vive.Values.ValueInputs

namespace Vive.Values.ScalarInputs

private def literalSlot (value : UInt64) := s!"(call word {value})"

private def isLiteralSlot (name : String) := name.startsWith "(call word "

/-- Recover a materialized word from its checked initializer. The checker prevents
    calls from writing back to this compiler-owned local. -/
def wordActual? (p : CheckedProc) (actual : Nat) : Option UInt64 := do
  let formals := p.decl.args.length
  guard (formals ≤ actual)
  let slot ← p.decl.locals[actual - formals]?
  guard (isLiteralSlot slot.name)
  p.code.findSome? fun
    | .step (.set dst (.lit n)) .. => if dst == actual then some n else none
    | _ => none

/-- Materialize each distinct literal in an unspellable local at entry. Branches
    to the original first line skip that prelude, and the caller's instructions
    keep their original source locations. Checked calls cannot write this local. -/
def expandLiterals (d : Proc) : Result Proc := do
  let hasLiteral := d.body.any fun line => match line.words with
    | "call" :: _ :: actuals => actuals.any fun token => token.front.isDigit || token.front == '"'
    | ["field input", _, _] => true
    | _ => false
  unless hasLiteral do return d
  let mut values : Array UInt64 := #[]
  let mut byteSlots : Array Slot := #[]
  let mut fieldSlots : Array Slot := #[]
  let mut body := #[]
  for line in d.body do
    match line.words with
    | "call" :: callee :: rest =>
      let (actuals, suffix) := rest.span (fun s => s != "?" && s != "->" && s != "else")
      let mut names := #[]
      for actual in actuals do
        if actual.front == '"' then
          let data ← problemAt line.location (ByteLiterals.decode actual)
          let (name, slots) := ByteLiterals.bind byteSlots data line.location
          byteSlots := slots
          names := names.push name
        else if let some value ← problemAt line.location (wordLiteral? actual) then
          unless values.contains value do values := values.push value
          names := names.push (literalSlot value)
        else names := names.push actual
      body := body.push { line with words := "call" :: callee :: (names.toList ++ suffix) }
    | ["field input", dst, src] =>
      fieldSlots := fieldSlots.push { name := dst, ty := .word, location := some line.location }
      body := body.push { line with words := ["ref.word", dst, src] }
    | _ => body := body.push line
  if values.isEmpty && byteSlots.isEmpty && fieldSlots.isEmpty then return d
  let slots : List Slot := values.toList.map fun value =>
    { name := literalSlot value, ty := .word, location := some d.location }
  if d.slots.any (fun slot => isLiteralSlot slot.name) || d.body.any (fun line => line.words.any isLiteralSlot) then
    throw "reserved call literal name in procedure"
  let initializers : Array Line := values.map fun value =>
    { location := d.location, words := ["set", literalSlot value, toString value] }
  return { d with
    locals := d.locals ++ byteSlots.toList ++ slots ++ fieldSlots.toList
    body := initializers ++ body
    labels := d.labels.map fun (label, pc) => (label, pc + values.size) }

private def requireReadOnly (p : Checked) (target : CheckedProc) (position : Nat) (actual : String) : Result Unit :=
  let accepted := if target.decl.foreignSymbol.isSome then Foreign.retainedInput target.decl position
    else preserves p target position
  if accepted then .ok ()
  else .error s!"{actual} requires a verified read-only scalar parameter. '{target.decl.name}.{target.decl.args[position]!.name}' may write back"

private def candidateCalls (caller : CheckedProc) (slotCount firstLiteral : Nat) : List (Nat × String × List Nat) := Id.run do
  let mut calls := []
  for h : pc in [:caller.code.size] do
    if let .step (.call name _ args _) .. := caller.code[pc] then
      unless args.Nodup && (slotCount == firstLiteral || args.all (· < firstLiteral)) do
        calls := (pc, name, args) :: calls
  return calls.reverse

/-- Repeated positions and literals have no separate caller places available
    for writeback. Once a resolved parameter is verified, every call in this
    checked program can use that result. -/
def checkCalls (program : Checked) (sources : List Proc) : Result Unit := do
  let mut verified : Std.HashSet Formal := {}
  for (caller, source) in program.procs.zip sources do
    let firstLiteral := source.slots.length
    let slots := (ValueInputs.bodyScope caller.decl).slots.toArray
    for (pc, name, args) in candidateCalls caller slots.size firstLiteral do
      let selected := args.zipIdx.filter fun (slot, _) =>
        slots[slot]!.ty.isScalar && (slot ≥ firstLiteral || args.count slot > 1)
      if selected.isEmpty then continue
      let some target := program.findProc? name | throw s!"unknown procedure '{name}'"
      for (slot, position) in selected do
        let key := (name, position)
        if verified.contains key then continue
        let actual := slots[slot]!.name
        let what := if FieldProjection.isActual actual then actual
          else if slot ≥ firstLiteral then "a word literal" else s!"repeated '{actual}'"
        problemAt caller.decl.body[pc]!.location (requireReadOnly program target position what)
        verified := verified.insert key

end Vive.Values.ScalarInputs
