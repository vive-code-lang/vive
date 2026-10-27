import Vive.Values.Syntax
import Vive.Values.RangeFacts

namespace Vive.Values.ScalarInputs

/-- The success footprint covers writes on either return edge. Unknown writes
    or passing the slot to another call prevent this certificate. -/
def untouched (i : Nat) (op : Op) :=
  (Range.writtenSlots true op).any fun changed => !changed.contains i

def keeps (i : Nat) : Instr → Bool
  | .step op .. => untouched i op
  | _ => true

def readOnly (callee : CheckedProc) (i : Nat) : Bool :=
  callee.decl.foreignSymbol.isNone &&
    (callee.decl.args[i]?).any (fun s => s.live && s.ty.isScalar) &&
    callee.code.all (keeps i)

private def literalSlot (value : UInt64) := s!"(call word {value})"

/-- Materialize each distinct literal in an unspellable local at entry. Branches
    to the original first line skip that prelude, and the caller's instructions
    keep their original source locations. Checked calls cannot write this local. -/
def expandLiterals (d : Proc) : Result Proc := do
  let hasLiteral := d.body.any fun line => match line.words with
    | "call" :: _ :: actuals => actuals.any fun token => token.front.isDigit
    | _ => false
  unless hasLiteral do return d
  let mut values : Array UInt64 := #[]
  let mut body := #[]
  for line in d.body do
    match line.words with
    | "call" :: callee :: rest =>
      let (actuals, suffix) := rest.span (fun s => s != "?" && s != "->" && s != "else")
      let mut names := #[]
      for actual in actuals do
        if let some value ← problemAt line.location (wordLiteral? actual) then
          unless values.contains value do values := values.push value
          names := names.push (literalSlot value)
        else names := names.push actual
      body := body.push { line with words := "call" :: callee :: (names.toList ++ suffix) }
    | _ => body := body.push line
  if values.isEmpty then return d
  let slots : List Slot := values.toList.map fun value =>
    { name := literalSlot value, ty := .word, location := some d.location }
  let reserved := fun (s : String) => s.startsWith "(call word "
  if d.slots.any (fun slot => reserved slot.name) || d.body.any (fun line => line.words.any reserved) then
    throw "reserved call literal name in procedure"
  let initializers : Array Line := values.map fun value =>
    { location := d.location, words := ["set", literalSlot value, toString value] }
  return { d with
    locals := d.locals ++ slots
    body := initializers ++ body
    labels := d.labels.map fun (label, pc) => (label, pc + values.size) }

private def requireReadOnly (target : CheckedProc) (position : Nat) (actual : String) : Result Unit :=
  if readOnly target position then .ok ()
  else .error s!"{actual} requires a verified read-only scalar parameter. '{target.decl.name}.{target.decl.args[position]!.name}' may write back"

/-- Repeated positions and literals have no separate caller places available
    for writeback. Validate their actual target bodies after every call is resolved. -/
def checkCalls (program : Checked) (caller : CheckedProc) (firstLiteral : Nat) : Result Unit := do
  let slots := caller.decl.slots.toArray
  for (instruction, pc) in caller.code.toList.zipIdx do
    let .step (.call name _ args _) .. := instruction | continue
    if args.Nodup && (slots.size == firstLiteral || args.all (· < firstLiteral)) then continue
    let selected := args.zipIdx.filter fun (slot, _) =>
      slot ≥ firstLiteral || (slots[slot]!.ty.isScalar && args.count slot > 1)
    if selected.isEmpty then continue
    let some target := program.procs.find? (·.decl.name == name) | throw s!"unknown procedure '{name}'"
    for (slot, position) in selected do
      let what := if slot ≥ firstLiteral then "a word literal" else s!"repeated '{slots[slot]!.name}'"
      problemAt caller.decl.body[pc]!.location (requireReadOnly target position what)

end Vive.Values.ScalarInputs
