-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies.Dispatch
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Scalar
import Vive.Surface.Syntax.Bounds
import Vive.Core.Syntax.Alternatives

/-! Expand each nominal header once into fields or ordered cases.
    Staged projection and body admission use the same reader. -/
namespace Vive.Source.Headers
open Surface hiding Cursor
open Rows (Cursor Row)

/-- Attach an initializer to its field group, whether adjacent or spaced. -/
private def initializedFields (words : List String) (ty? : Option String) : List String :=
  if !words.any (·.contains '=') then words else
    join (words.flatMap fun w => ((w.replace "=" " = ").splitOn " ").filter (!·.isEmpty))
where
  field (name val : String) :=
    let name := if name.contains ':' || name.startsWith ".." then name else ty?.elim name fun ty => name ++ ":" ++ ty
    name ++ "=" ++ val
  join : List String → List String
    | key :: "=" :: "-" :: val :: rest => field key ("-" ++ val) :: join rest
    | key :: "=" :: val :: rest => field key val :: join rest
    | key :: rest => key :: join rest
    | [] => []

private def integerLiteral? (val : String) : Option Int := do
  let neg := val.startsWith "-"
  let n ← number.value? (if neg then val.drop 1 else val)
  return if neg then -(n : Int) else n

private def fieldDefault? (val : String) : Option Int :=
  integerLiteral? val <|> Frame.integerMember? val

private def initializer (header : Line) (field : String) : Except String (Option (String × Int)) := do
  if !field.contains '=' then return none
  let [member,value] := field.splitOn "=" | header.problem "invalid integer field default"
  unless member.contains ':' do header.problem "a field default needs a type"
  let some n := fieldDefault? value | header.problem "invalid integer field default"
  return some (member.takeWhile (· != ':'),n)

private def emptyMarker (s : String) := s == "zero" || s.startsWith "zero("

/-- Named initializers here belong only to the declared empty value.
    Ordinary constructors retain their declared field defaults. -/
private def readEmpty (header : Line) (derives : List String) :
    Except String (Option (List (String × Int)) × List String) := do
  let (before, rest) := derives.span (!emptyMarker ·)
  let arg :: tail := rest | return (none, derives)
  let rest := fun after => if before ++ after == ["derive"] then [] else before ++ after
  let spec := match arg,tail with
    | "zero", opts :: next => if opts.startsWith "(" then ("zero" ++ opts) :: next else []
    | "zero", [] => []
    | _,_ => arg :: tail
  if spec.isEmpty then return (some [], rest tail)
  let (items, ends) := spec.span (fun item => !item.endsWith ")")
  let end_ :: after := ends | header.problem "expected ')' after empty fields"
  let body := ((" ".intercalate (items ++ [end_])).drop 5).dropRight 1
  let values ← (body.splitOn ",").mapM fun t => do
    let [k,v] := t.splitOn ":" | header.problem "expected name: literal in derive zero"
    let k := k.trim
    unless Identifier.valid k true do header.problem "expected a field name in derive zero"
    let some n := fieldDefault? v.trim | header.problem "expected an integer literal in derive zero"
    return (k,n)
  return (some values, rest after)

/-- Core uses a distinct field identity for each payload position. -/
private def payloadFields (fields : List String) : List String :=
  (Core.Syntax.Variants.alternatives (fields.drop 1)).flatMap fun arm => match arm with
    | tag :: payload => groupTypes id (fun w suffix =>
        tag ++ "." ++ (if w.contains ':' then w else w ++ suffix)) payload ""
    | [] => []

/-- Expand field groups for constructor metadata. Preserve the ordinary
    declaration spelling for type resolution and layout admission. -/
def completeHeader (header : Line) (words : List String) : Except String Declaration := do
  let build := fun fields => {header with content := .text (Frame.TypeNames.dataNotation fields)}
  let (opaque_,_,kind :: raw :: tail) := recordModifiers words | return {header := build words}
  if kind == "domain" then
    let path := header.file.getD "<source>"
    let tokens ← lexFrame path (" ".intercalate words) header.number
    let (bound,_) ← Pass.finish (Parser.domainWords <* Surface.expect "<eof>") {path,tokens}
    return {header := {header with content := .text bound}}
  let variant := kind == "variant"
  let initialized := fun (w : String) => w != "=" && w.contains '='
  unless (kind == "record" || kind == "resource" || variant) && tail.any (fun w => emptyMarker w || initialized w) do
    return {header := build words}
  let members := recordMembers tail
  let (empty, derives) ← readEmpty header members.derives
  if !variant && empty.isSome && (kind == "resource" || !opaque_ || members.allocator.isSome || members.anchor.isSome || members.paired.isSome) then
    header.problem "derive zero needs an opaque owned product"
  let settings := words.take (words.length - members.fields.length - members.derives.length)
  let mut defaults := []
  let mut fields := members.fields
  if fields.any initialized then
    let typed := if variant then payloadFields fields else members.productFields
    defaults ← typed.filterMapM (initializer header)
    fields := fields.map fun w => if w == "=" then w else w.takeWhile (· != '=')
  return {header := build (settings ++ fields ++ derives),
          fieldDefaults? := if defaults.isEmpty then none else some defaults,
          emptyValue? := empty.map (raw, ·)}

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
  let fields ← spreadFields line codes (initializedFields words ty)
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
    let layout := ["type",name,"packed"] ++ rest ++ fields.toList
    return {header := {header with content := .text layout}}
  let members := recordMembers rest
  if !fields.isEmpty && !members.fields.isEmpty then
    header.problem s!"put {kind} fields on the header or in an indented block"
  let settings := header.words.take (header.words.length - members.fields.length - members.derives.length)
  let body := (← complete header members.fields) ++ fields.toList
  -- Early indices need case names before staged field sources are available.
  if indexOnly then return {header := {header with content := .text (settings ++ body)}}
  let body ← if kind == "variant" then variantBody header body defaultType codes else pure body
  completeHeader header (settings ++ body ++ members.derives ++ traits)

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
