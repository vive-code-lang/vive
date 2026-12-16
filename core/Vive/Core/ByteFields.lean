import Vive.SourceSlots.Names
import Vive.Source.Call
import Vive.Source.StorageOps
import Vive.Core.IR.ByteFields
import Vive.Core.ByteLayout
import Vive.Core.IR.Declarations
import Vive.Core.WordLiteral
import Vive.Core.SourceScope
import Vive.Identifier.Qualified

/-! Named offsets and endian widths for existing reads and writes through byte views. -/
namespace Vive.Core

namespace ByteFields

def literal (token : String) : Result UInt64 := do
  let some n ← wordLiteral? token | throw s!"expected an unsigned byte offset or extent, got '{token}'"
  return n

def addField (name : String) (extent : UInt64) (fields : List ByteField) (entry : String) : Result (List ByteField) := do
  let [field, spec] := entry.splitOn ":" | throw s!"expected field:layout@offset, got '{entry}'"
  let [encoding, atByte] := spec.splitOn "@" | throw s!"expected layout@offset, got '{spec}'"
  let field ← SourceSlots.identifier field
  if field == "extent" then throw "'extent' names the total byte length"
  if fields.any (·.name == field) then throw s!"duplicate byte field '{name}.{field}'"
  let offset ← literal atByte
  let layout ← ByteLayout.parse encoding
  let some stop := (layout.literalEnd? offset).filter (· ≤ extent)
    | throw s!"field '{name}.{field}' extends beyond byte {extent}"
  if let some other := fields.find? fun f =>
      f.offset < stop && offset.toNat < f.offset.toNat + f.layout.bytes then
    throw s!"overlapping byte fields '{name}.{other.name}' and '{name}.{field}'"
  return ⟨field, offset, layout⟩ :: fields

def parse (words : List String) : Result ByteFields := do
  let "bytefields" :: name :: size :: entries := words
    | throw "expected 'bytefields Name extent field:layout@offset ...'"
  let name ← SourceSlots.declaration name
  let extent ← literal size
  if entries.isEmpty then throw s!"empty byte layout '{name}'"
  let fields ← entries.foldlM (addField name extent) []
  return ⟨name, extent, fields.reverse⟩

def register (layouts : List ByteFields) (ln : Line) : Result (List ByteFields) := do
  let layout ← problemAt ln.location (parse ln.words)
  if layouts.any (·.name == layout.name) then
    throw s!"{ln.location}: duplicate byte layout '{layout.name}'"
  return layout :: layouts

def collect (lines : List Line) : Result (List ByteFields) := do
  return (← lines.foldlM register []).reverse

/-- The linker retains layouts by identity. An instruction names a layout
    by one of the labels selected in its defining file. -/
def visible (layouts : List ByteFields) (names : List (String × String)) : List ByteFields :=
  let byKey := Std.HashMap.ofList (layouts.map fun d => (d.name,d))
  names.filterMap fun (name,key) => byKey[key]?.map fun d => {d with name}

def named (layouts : List ByteFields) (name : String) : Result ByteFields := do
  let some layout := layouts.find? (·.name == name) | throw s!"unknown byte layout '{name}'"
  return layout

def field? (layouts : List ByteFields) (token : String) : Result (Option ByteField) := do
  let some (name,field) := Identifier.qualified token | return none
  let layout ← named layouts name
  let some f := layout.fields.find? (·.name == field) | throw s!"unknown byte field '{token}'"
  return some f

def isExtent (token : String) : Bool :=
  token.utf8ByteSize > 7 && token.endsWith ".extent"

inductive Receiver where
  | slot | record | layout

/-- A numeric position still prefers a visible layout to a projected field. -/
def operandReceiver (layouts : List ByteFields) (receiver : String → Receiver) (name : String) : Receiver :=
  match receiver name with
  | .record => if layouts.any (·.name == name) then .layout else .slot
  | kind => kind

def extentWord (layouts : List ByteFields) (receiver : String → Receiver) (token : String) : Result String := do
  if isExtent token then
    if let some (name,"extent") := Identifier.qualified token then
      match receiver name with
      | .slot => return token
      | .record =>
        if layouts.any (·.name == name) then
          throw s!"'{token}' is ambiguous between a record field and a byte-layout extent. Rename the local record or use ref.field"
        return token
      | .layout => return toString (← named layouts name).extent
  return token

def extentOperand (layouts : List ByteFields) (receiver : String → Receiver)
    (roles : Array Vive.Source.StorageOp.Role) (item : String × Nat) : Result String :=
  if roles[item.2]? matches some .place | some .view then .ok item.1
  else extentWord layouts (operandReceiver layouts receiver) item.1

/-- Only call inputs denote values. After the writeback marker the
    same spelling designates a place in the caller. -/
def callExtents (layouts : List ByteFields) (receiver : String → Receiver) (args : List String) : Result (List String) :=
  (args.zip ("" :: args)).mapM fun (arg,previous) =>
    if previous == "=>" then .ok arg else extentWord layouts receiver arg

def extentArgs (layouts : List ByteFields) (receiver : String → Receiver)
    (command : String) (args : List String) : Result (List String) := do
  if Vive.Source.Call.direct command then
    let callee :: rest := args | return []
    let (actuals, edges) := rest.span Vive.Source.Call.argument
    return callee :: ((← callExtents layouts receiver actuals) ++ edges)
  match command, args with
  | "set", [dst, src] => pure [dst, ← extentWord layouts receiver src]
  | _, _ =>
    let roles := Vive.Source.StorageOp.operandRoles command (args.takeWhile Vive.Source.Call.argument).length
    args.zipIdx.mapM (extentOperand layouts receiver roles)

/-- The fourth operand distinguishes a typed offset from a named field. -/
def fieldArgs? (layouts : List ByteFields) (command : String) (args : List String) :
    Result (Option (List String)) := do
  match command, args with
  | "bytes.read", dst :: view :: token :: tail =>
    if tail.head?.any Vive.Source.Call.argument then return none
    return (← field? layouts token).map fun f => [dst, view, toString f.offset, f.layout.spelling] ++ tail
  | "bytes.write", view :: token :: tail =>
    if tail.tail.head?.any Vive.Source.Call.argument then return none
    return (← field? layouts token).map fun f => [view, toString f.offset, f.layout.spelling] ++ tail
  | _, _ => return none

def operands? (layouts : List ByteFields) (receiver : String → Receiver)
    (command : String) (args : List String) : Result (Option (List String)) := do
  if args.any isExtent then
    let args ← extentArgs layouts receiver command args
    return some ((← fieldArgs? layouts command args).getD args)
  fieldArgs? layouts command args

/-- Expand only the two byte-field positions and qualified extent literals. -/
def resolveText (layouts : List ByteFields) (receiver : String → Receiver) (line : Line) : Result Line := do
  let first :: rest := line.words | return line
  if first.endsWith ":" then
    let command :: args := rest | return line
    let some expanded ← operands? layouts receiver command args | return line
    return { line with content := first :: command :: expanded }
  let some expanded ← operands? layouts receiver first rest | return line
  return { line with content := first :: expanded }

def resolveLine (layouts : List ByteFields) (receiver : String → Receiver) (line : Line) : Result Line :=
  match line.content with
  | .supplied c => do
    let args ← callExtents layouts receiver c.args
    return {line with content := .supplied {c with args}}
  | _ => resolveText layouts receiver line

end ByteFields
end Vive.Core
