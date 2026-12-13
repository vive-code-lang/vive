-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies.Dispatch
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Nominal
import Vive.Core.Syntax.Alternatives

/-! Expand each nominal header once into fields or ordered cases.
    Staged projection and body admission use the same reader. -/
namespace Vive.Source.Headers
open Surface hiding Cursor
open Rows (Cursor Row)

/-- Spread a table's first column or a code family's labels in source order.
    Publish typed fields so a label such as `read` cannot become a marker. -/
private def spreadFields (line : Line) (codes : Frame.Codes) (words : List String) : Except String (List String) := do
  unless words.any (·.startsWith "..") do return words
  let mut out := #[]
  let mut flags := #[]
  let mut first := true
  for word in words do
    if word.startsWith ".." then
      let name := (word.drop 2).takeWhile (· != ':')
      let suffix := word.drop (2 + name.length)
      unless Frame.Codes.familyName name && suffix.length > 1 do line.problem "expected ..Collection:Type"
      let arity := match codes.namedRows? name with | some (.table t) => t.width | _ => 1
      let rows ← (({codes} : Frame.Family.Scope).rows name false arity).mapError (line.location ++ ": " ++ ·)
      if rows.isEmpty then line.problem s!"expected fields from '{name}'"
      for i in [:rows.size] do
        let key := rows[i]![0]?.getD ""
        unless Identifier.valid key true do line.problem s!"expected a field name in '{name}', found '{key}'"
        if i > 0 then out := out ++ flags
        out := out.push (key ++ suffix)
    else out := out.push word
    if word.contains ':' then
      flags := #[]
      first := true
    else if first && RecordMembers.isMarker word then flags := flags.push word
    else first := false
  return out.toList

private def fieldGroup (line : Line) (words : List String) (ty : Option String) (codes : Frame.Codes) :
    Except String (List String) := do
  let fields ← spreadFields line codes (Frame.Nominal.initializedFields words ty)
  return ty.elim fields (fun t => RecordMembers.defaultGroup t true fields)

/-- The case name never receives a payload type or initializer. -/
private def variantBody (line : Line) (words : List String) (defaultType : Option String) (codes : Frame.Codes) :
    Except String (List String) := do
  let "=" :: body := words | line.problem "write '= Case | Other' or indent the cases below the variant"
  if defaultType.isNone && !body.any (fun w => w.contains '=' || w.startsWith "..") then return words
  let arms ← (Core.Syntax.Variants.alternatives body).mapM fun arm => do
    let tag :: payload := arm | return []
    return tag :: (← fieldGroup line payload defaultType codes)
  return "=" :: List.intercalate ["|"] arms

/-- Complete groups on each line so a stray name or marker cannot
    change the next row. Nominal admission still resolves every type. -/
private def productDeclaration (header : Line) (start : Cursor) (text : String)
    (defaultType : Option String) (codes : Frame.Codes) (indexOnly : Bool) : Except String Declaration := do
  let (hidden,mobile,head) := recordModifiers header.words
  let kind :: name :: rest := head | header.problem "expected a nominal declaration"
  if kind == "type" && rest.head? == some "packed" then
    header.problem s!"write 'packed {name}' to declare a wire layout"
  if kind == "packed" && (hidden || mobile) then
    header.problem "a packed layout describes borrowed bytes and has no product permissions"
  let complete (line : Line) (words : List String) := do
    unless ["record","resource"].contains kind do return words
    if words.head? == some "vtable" || words matches ["dynamic",_] then return words
    fieldGroup line words defaultType codes
  let (fields,traits) ← Rows.foldM text (fun r (state : Array String × List String) => do
    if let some n := Surface.Lexer.noteRows? r.slice then
      return (state,r.after.extent (Bodies.afterNote r n))
    let words := nominalTokens r.slice
    let word :: _ := words | return (state,{})
    let line : Line := ⟨r.number,words,header.file,1⟩
    unless state.2.isEmpty do line.problem "derive must end the product"
    if word == "derive" then return ((state.1,words),{})
    if kind == "variant" then
      if words.contains "|" then line.problem "put each variant case on its own indented line"
      let marker := if state.1.isEmpty then "=" else "|"
      return ((state.1.push marker ++ words.toArray,[]),{})
    if declarationWord word then
      line.problem "expected fields, indent only members of the product"
    let words ← complete line words
    unless words.getLast!.contains ':' && (RecordMembers.expand [] [] (RecordMembers.selections words).1).isSome do
      line.problem "expected a complete typed field group on this line"
    return ((state.1 ++ words.toArray,[]),{})) start (#[],[])
  if kind == "packed" then
    unless traits.isEmpty do header.problem "a packed layout describes borrowed bytes"
    return {header := {header with content := .text (Frame.Nominal.packedWords name (rest ++ fields.toList))}}
  let members := recordMembers rest
  if !fields.isEmpty && !members.fields.isEmpty then
    header.problem s!"put {kind} fields on the header or in an indented block"
  let settings := header.words.take (header.words.length - members.fields.length - members.derives.length)
  let body := (← complete header members.fields) ++ fields.toList
  -- Early indices need case names before staged field sources are available.
  if indexOnly then return {header := {header with content := .text (settings ++ body)}}
  let body ← if kind == "variant" then variantBody header body defaultType codes else pure body
  Frame.Nominal.declaration header (settings ++ body ++ members.derives ++ traits)

def indentedProduct (file : Option String) (text : String) (first : Nat) (defaultType : Option String)
    (codes : Frame.Codes := {}) (indexOnly := false) : Except String Declaration := do
  let start := ({number := first - 1} : Cursor).row text
  let raw := nominalTokens start.slice
  let (exported,words) := nominalHeader raw
  if raw[if exported then 1 else 0]? == some "private" then
    failAt (file.getD "<source>") (Site.atPosition first 1) "S_SYNTAX"
      "omit pub for a local type name. Use opaque record or opaque variant to hide its representation."
  let d ← productDeclaration ⟨first,words,file,1⟩ start.after text defaultType codes indexOnly
  return {d with exported}

end Vive.Source.Headers
