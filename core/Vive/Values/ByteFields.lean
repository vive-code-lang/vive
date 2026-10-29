import Vive.SourceSlots
import Vive.Values.ByteLayout
import Vive.Values.LiteralTable

/-! Named offsets and endian widths for existing reads and writes through byte views. -/
namespace Vive.Values

structure ByteField where
  name : String
  offset : UInt64
  layout : ByteLayout
  deriving Repr

structure ByteFields where
  name : String
  extent : UInt64
  fields : List ByteField
  deriving Repr

namespace ByteFields

private def literal (token : String) : Result UInt64 := do
  let some n ← wordLiteral? token | throw s!"expected an unsigned byte offset or extent, got '{token}'"
  return n

def parse (words : List String) : Result ByteFields := do
  let "bytefields" :: name :: size :: entries := words
    | throw "expected 'bytefields Name extent field:layout@offset ...'"
  let name ← SourceSlots.identifier name
  let extent ← literal size
  if entries.isEmpty then throw s!"empty byte layout '{name}'"
  let mut fields : List ByteField := []
  for entry in entries do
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
    fields := ⟨field, offset, layout⟩ :: fields
  return ⟨name, extent, fields.reverse⟩

private def named (layouts : List ByteFields) (name : String) : Result ByteFields := do
  let some layout := layouts.find? (·.name == name) | throw s!"unknown byte layout '{name}'"
  return layout

private def field? (layouts : List ByteFields) (token : String) : Result (Option ByteField) := do
  unless token.contains '.' do return none
  let [name, field] := token.splitOn "." | return none
  let layout ← named layouts name
  let some f := layout.fields.find? (·.name == field) | throw s!"unknown byte field '{token}'"
  return some f

private def isExtent (token : String) : Bool :=
  token.utf8ByteSize > 7 && token.endsWith ".extent"

private def extentWord (layouts : List ByteFields) (recordReceiver : String → Bool) (token : String) : Result String := do
  if isExtent token then
    if let [name, "extent"] := token.splitOn "." then
      if recordReceiver name then
        if layouts.any (·.name == name) then
          throw s!"'{token}' is ambiguous between a record field and a byte-layout extent. Rename the local record or use ref.field"
        return token
      return toString (← named layouts name).extent
  return token

private def instruction? (layouts : List ByteFields) (recordReceiver : String → Bool)
    (words : List String) : Result (Option (List String)) := do
  let command :: args := words | return none
  let usesExtent := args.any isExtent
  let args ← if usesExtent then do
    let resolve := extentWord layouts
    match command, args with
    | "set", [dst, src] => pure [dst, ← resolve recordReceiver src]
    | "call", callee :: rest =>
      let (actuals, edges) := rest.span fun arg => arg != "?" && arg != "else" && arg != "->"
      pure (callee :: ((← actuals.mapM (resolve recordReceiver)) ++ edges))
    | _, _ => args.mapM (resolve (fun _ => false))
  else pure args
  match command, args with
  | "bytes.read", dst :: view :: token :: tail =>
    if let some f ← field? layouts token then
      return some (["bytes.read", dst, view, toString f.offset, f.layout.spelling] ++ tail)
  | "bytes.write", view :: token :: tail =>
    if let some f ← field? layouts token then
      return some (["bytes.write", view, toString f.offset, f.layout.spelling] ++ tail)
  | _, _ => pure ()
  return if usesExtent then some (command :: args) else none

/-- Expand only the two byte-field positions and qualified extent literals. -/
def resolveLine (layouts : List ByteFields) (recordReceiver : String → Bool) (line : Line) : Result Line := do
  if let label :: body := line.words then
    if label.endsWith ":" then
      let some expanded ← instruction? layouts recordReceiver body | return line
      return { line with words := label :: expanded }
  let some expanded ← instruction? layouts recordReceiver line.words | return line
  return { line with words := expanded }

end ByteFields
end Vive.Values
