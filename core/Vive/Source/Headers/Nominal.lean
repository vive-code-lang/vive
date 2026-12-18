-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies.Dispatch
import Vive.Source.Rows.Tokens
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Scalar
import Vive.Surface.Syntax.Bounds
import Vive.Core.Syntax.Alternatives
import Vive.Core.StorageProvider

/-! Expand each nominal header once into fields or ordered cases.
    Staged projection and body admission use the same reader. -/
namespace Vive.Source.Headers
open Surface hiding Cursor
open Rows (Cursor Row foldWords)

/-- Attach an initializer to its field group, whether adjacent or spaced. -/
private def initializedFields (words : List String) (ty? : Option String) : List String :=
  if !words.any (·.contains '=') then words else
    join (words.flatMap split) []
where
  split (w : String) :=
    let parts := (w.splitOn "=").map (·.splitOn " ")
    (List.intercalate ["="] parts).filter (!·.isEmpty)
  field (name val : String) :=
    let name := if name.contains ':' || name.startsWith ".." then name else ty?.elim name fun ty => name ++ ":" ++ ty
    name ++ "=" ++ val
  join : List String → List String → List String
    | key :: "=" :: ty :: "(" :: "-" :: val :: ")" :: rest, rev =>
      join rest (field key (ty ++ "(-" ++ val ++ ")") :: rev)
    | key :: "=" :: ty :: "(" :: val :: ")" :: rest, rev =>
      join rest (field key (ty ++ "(" ++ val ++ ")") :: rev)
    | key :: "=" :: "-" :: val :: rest, rev => join (key :: "=" :: ("-" ++ val) :: rest) rev
    | key :: "=" :: val :: rest, rev => join rest (field key val :: rev)
    | key :: rest, rev => join rest (key :: rev)
    | [], rev => rev.reverse
  termination_by xs _ => xs.length

private def fieldDefault? (val : String) : Option Int :=
  if val.front == '-' && val.back == ')' then Frame.TypeNames.typedBound? val
  else Frame.primitiveCell? val <|> Frame.integerConstant? val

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
    unless validMember k.trim do Frame.invalidCodeRow header "expected a field name in derive zero"
    let k := memberName k.trim
    let some n := fieldDefault? v.trim | header.problem "expected an integer literal in derive zero"
    return (k,n)
  return (some values, rest after)

/-- Core uses a distinct field identity for each payload position. -/
private def payloadFields (fields : List String) : List String :=
  (Core.Syntax.Variants.declaredArms fields).flatMap fun arm => match arm with
    | tag :: payload => payload.map (tag ++ "." ++ ·)
    | [] => []

/-- Expand field groups for constructor metadata. Preserve the ordinary
    declaration spelling for type resolution and layout admission. -/
def completeHeader (header : Line) (words : List String) : Except String Declaration := do
  let build := fun fields => {header with content := .text (Frame.TypeNames.dataNotation fields)}
  let (opaque_,_,kind :: raw :: tail) := recordModifiers words | return {header := build words}
  if kind == "domain" then
    let path := header.file.getD "<source>"
    let tokens ← lex path (" ".intercalate words) header.number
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

private def spread (w : String) := w.front == '.' && w.startsWith ".."
private def spreadName (w : String) := (w.drop 2).takeWhile (· != ':')

abbrev SpreadLookup := Site → String → Option Frame.Codes
/-- One lexical catalog per spread, in the order of the original fields. -/
private abbrev Sources := List (Option Frame.Codes)
private abbrev FieldReader := StateT Sources (Except String)

/-- Spread a table's first column or a code family's labels in source order.
    Publish typed fields so a label such as `read` cannot become a marker. -/
private def spreadFields (line : Line) (codes : Frame.Codes) (words : List String) : FieldReader (List String) := do
  unless words.any spread do return words
  let mut out := #[]
  let mut flags := #[]
  let mut first := true
  for word in words do
    if spread word then
      let raw := spreadName word
      let suffix := word.drop (2 + raw.length)
      unless validMemberPath raw && suffix.length > 1 do
        Frame.invalidCodeRow line "expected ..Collection:Type. Quote each hyphenated name with backticks."
      let name := labelPath raw
      let codes := ((← get).headD none).getD codes
      modify List.tail
      let arity := match codes.namedRows? name with | some (.table t) => t.width | _ => 1
      let rows ← (({codes} : Frame.Family.Scope).resolveRows name false arity).tryCatch (Frame.invalidCodeRow line)
      if rows.isEmpty then Frame.invalidCodeRow line s!"expected fields from '{name}'"
      for i in [:rows.size] do
        let key := rows[i]![0]?.getD ""
        unless validMember key do Frame.invalidCodeRow line s!"expected a field name in '{name}', found '{key}'"
        if i > 0 then out := out ++ flags
        out := out.push (key ++ suffix)
    else out := out.push word
    if word.contains ':' then
      flags := #[]
      first := true
    else if first && RecordMembers.isMarker word then flags := flags.push word
    else first := false
  return out.toList

private def fieldGroup (line : Line) (words : List String) (ty : Option String)
    (codes : Frame.Codes) : FieldReader (List String) := do
  let fields ← spreadFields line codes (initializedFields words ty)
  return ty.elim fields (fun t => RecordMembers.defaultGroup t true fields)

/-- The case name never receives a payload type or initializer. -/
private def variantBody (line : Line) (words : List String) (defaultType : Option String)
    (codes : Frame.Codes) : FieldReader (List String) := do
  let "=" :: body := words | line.problem "write '= Case | Other' or indent the cases below the variant"
  if defaultType.isNone && !body.any (fun w => w.contains '=' || spread w) then return words
  let arms ← (Core.Syntax.Variants.alternatives body).mapM fun arm => do
    let tag :: payload := arm | return []
    return tag :: (← fieldGroup line payload defaultType codes)
  return "=" :: List.intercalate ["|"] arms

def wordTokens (row : Row) (words : List String) (grouped := false) : Array Token := Id.run do
  foldWords row words grouped #[] fun out _ line col word =>
    pure (out.push ((Site.atPosition line col).token word))

def rawBinders (r : Row) (params : List String) : List (String × Site) := Id.run do
  if params.isEmpty then return []
  let .ok tokens := lex "<source>" r.slice.toString r.number | return []
  return Frame.parameterSites tokens params

def withParameters (route : TypeLookup) (r : Row) (name : String) :=
  if !name.contains '<' then route else
  route.shadow (rawBinders r ((Core.declaredProc name).toOption.map (·.params) |>.getD []))

/-- A local type operand with a minus sign needs the same lexical
    reader as a template. It can resolve its own names directly. -/
def lexicalTypes (route? : Option TypeLookup) (text : Substring) : Option TypeLookup :=
  route? <|> if text.contains '-' then some {name? := fun _ n => some n} else none

def memberType (route : TypeLookup) (path ty : String) (line start : Nat) : Except String String := do
  unless ty.any (fun c => c == '<' || c == '[' || c == '&' || c == '@' || c == '`' || c == '-') do
    return ← SyntaxResult.inFile path (route.bindAt (Site.atPosition line start) ty)
  let ts ← lex path ty line
  let args := ts.pop.map fun t =>
    if t.line != line then t else {t with toSite := Site.atPosition line (start + t.column - 1)}
  discard <| Pass.finish (Parser.checkTypeWords args 0 args.size) {path,tokens := args}
  SyntaxResult.inFile path (typeArguments (some route) args.toList)

/-- Bind before completing a group or flattening an indented declaration.
    Each type atom still has the column of its own template argument. -/
private def memberTypes (route? : Option TypeLookup) (path kind : String)
    (row : Row) (words : List String) (skip := 0) (grouped := false)
    (spread? : SpreadLookup := fun _ _ => none) : Except String (List String × Sources) := do
  let some route := route? | return (words,[])
  let (_,result,sources) ← foldWords row words grouped ("",[],[]) fun (previous,out,sources) i line col w => do
    let rhs := (kind == "type" && previous == "=") ||
      (kind != "proc" && previous == "anchored" && !w.contains ':')
    unless i >= skip && w.front != '@' && (rhs || w.contains ':') do return (w,w::out,sources)
    let offset := if rhs then 0 else (w.takeWhile (· != ':')).length + 1
    if offset >= w.length then return (w,w::out,sources)
    -- A physical slot's lender after @ is a Core name.
    let ty := (w.drop offset).takeWhile fun c => c != '=' && (c != '@' || kind != "proc")
    let bound ← if kind == "proc" && ty == "vacant" then pure ty else memberType route path ty line (col + offset)
    let sources := if !rhs && spread w then
        spread? (Site.atPosition line (col+2)) (labelPath (spreadName w)) :: sources
      else sources
    let updated := if bound == ty then w else w.take offset ++ bound ++ w.drop (offset + ty.length)
    return (w,updated::out,sources)
  return (result.reverse,sources.reverse)

/-- Each storage field owns an annotation. Keep the full row, including
    visibility, until the word reader has recovered each type's site. -/
def layoutHeader (route? : Option TypeLookup) (r : Row) (line : Line) : Except String Line := do
  let skip := if line.words.head? == some "pub" then 3 else 2
  let (words,_) ← memberTypes (lexicalTypes route? r.slice) (line.file.getD "<source>") "proc" r line.words skip
  return {line with content := .text words}

/-- Bind the types and frame names of a physical declaration at the
    authored columns. Keep commas until both kinds of names have sites. -/
def physicalProcedure (route? : Option TypeLookup) (r : Row) (line : Line) (words : List String) :
    Except String (Line × Procedure) := do
  let some route := lexicalTypes route? r.slice | return (line,← Declaration.parseProcedure {header := line})
  let raw := if words.contains "(" then words.flatMap Signature.groupWords else words
  let before := raw.takeWhile fun w => w != "in" && w != "("
  let name := (before.find? (·.contains '<')).getD ""
  let path := line.file.getD "<source>"
  let grouped := r.slice.contains '\n'
  let (bound,_) ← memberTypes (some (withParameters route r name)) path "proc" r raw before.length grouped
  let header := {line with content := .text (visibleHeader bound)}
  let p ← Declaration.parseProcedure {header}
  unless p.frame.hasGroups do return (header,p)
  let keys ← foldWords r raw grouped #[] fun keys _ line col w => do
    unless hasMarker w '%' do return keys
    let key ← Frame.Logical.issuedFrame route path (Site.atPosition line (col+1)) (w.drop 1)
    return keys.push ("%" ++ key)
  let use : String → StateM Nat String := fun w i =>
    if hasMarker w '%' then (keys[i]!,i+1) else (w,i)
  let bind : StateM Nat Signature := do
    let entry ← p.frame.entry.mapM fun
      | .group w => Field.group <$> use w
      | f => pure f
    let exit := fun (e : Exit) => do return {e with fields := ← e.fields.mapM use}
    return {p.frame with entry,ok := ← exit p.frame.ok,err := ← exit p.frame.err}
  return (header,{p with frame := bind.run' 0})

/-- Brackets on a packed field hold a byte offset. -/
private def packedOffset (field : String) : String := Id.run do
  unless field.endsWith "]" do return field
  let [head,n] := (field.dropRight 1).splitOn "[" | return field
  return head ++ "[" ++ number.decimal n ++ "]"

/-- Check typed fields, grouped names and selections before their row
    is flattened or any protected component loses its quotes. -/
private def checkFieldNames (line : Line) (words : List String) : Except String Unit := do
  for w in words do
    let name := w.takeWhile fun c => c != ':' && c != '='
    if !validMember name && RecordMembers.bare name false then
      Frame.invalidCodeRow line s!"use backticks around the field name '{name}'"

/-- A typed field contains its own separator. Case and selection names
    keep their quotes until the reader separates the derive clause. -/
private def fieldName (w : String) : String :=
  if w.front != '`' then w else
    let name := w.takeWhile (· != ':')
    if name == w then w else memberName name ++ w.drop name.length

/-- Domain names have their own token reader. Data headers share the
    spelling of their constructor and type parameters with type uses. -/
private def productName (kind name : String) :=
  if (name.front == '`' || name.back == '>') && kind != "domain" then
    Frame.TypeNames.expandNotation name else name

/-- Complete groups on each line so a stray name or marker cannot
    change the next row. Nominal admission still resolves every type. -/
private def productDeclaration (header : Line) (start : Cursor) (text : String)
    (defaults : Frame.PlaceTypes) (codes : Frame.Codes) (indexOnly : Bool) (route? : Option TypeLookup)
    (spread? : SpreadLookup) (initial : Sources) : Except String Declaration := do
  let (hidden,mobile,head) := recordModifiers header.words
  let kind :: raw :: rest := head | header.problem "expected a nominal declaration"
  if kind != "domain" && raw.contains '-' then
    let root := Targets.name raw
    let params := if root == raw then [] else (Core.TypeExpr.applicationArgs raw root).toOption.getD []
    unless (root :: params).all validMember do
      failAt (header.file.getD "<source>") (Site.atPosition header.number 1) "S_SYNTAX"
        "quote a hyphenated type name with backticks"
  let name := productName kind raw
  let defaultType := defaults.defaultType.map fun ty =>
    Frame.TypeNames.instantiate defaults.nominals (Frame.TypeNames.parameters name) ty
  let header := if name == raw then header else
    {header with content := .text (header.words.set (header.words.length-rest.length-1) name)}
  if kind == "type" && rest.head? == some "packed" then
    header.problem s!"write 'packed {name}' to declare a wire layout"
  if kind == "packed" && (hidden || mobile) then
    header.problem "a packed layout describes borrowed bytes and has no product permissions"
  let members := recordMembers rest labelName
  if ["record","resource","variant","packed","bytefields"].contains kind then
    checkFieldNames header (if kind == "packed" then rest else members.fields)
  let complete (line : Line) (words : List String) (sources : Sources) := do
    unless ["record","resource"].contains kind do return words
    if words.head? == some "vtable" || words matches ["dynamic",_] then return words
    (fieldGroup line words defaultType codes).run' sources
  let (fields,traits,sites) ← Rows.foldM text (fun r (state : List String × List String × Sources) => do
    let (fields,traits,sites) := state
    let path := header.file.getD "<source>"
    let (input,stop) ← Rows.grouped path r
    let skip := r.after.extent stop
    let (words,sources) ← memberTypes route? path kind input (lineTokens input.slice) 0 (stop.number != r.number) spread?
    let word :: _ := words | return (state,skip)
    let line : Line := ⟨r.number,words,header.file,1⟩
    unless traits.isEmpty do line.problem "derive must end the product"
    if word == "derive" then return ((fields,words,sites),skip)
    checkFieldNames line words
    if kind == "variant" then
      if words.contains "|" then line.problem "put each variant case on its own indented line"
      let marker := if fields.isEmpty then "=" else "|"
      return ((words.reverseAux (marker :: fields),[],sources.reverseAux sites),skip)
    if declarationWord word then
      line.problem "expected fields, indent only members of the product"
    let words ← complete line words sources
    unless words.getLast!.contains ':' && (RecordMembers.expand [] [] (RecordMembers.selections words).1).isSome do
      line.problem "expected a complete typed field group on this line"
    return ((words.reverseAux fields,[],[]),skip)) start ([],[],[])
  if kind == "packed" then
    unless traits.isEmpty do header.problem "a packed layout describes borrowed bytes"
    let layout := ["type",name,"packed"] ++ (rest ++ fields.reverse).map (packedOffset ∘ fieldName)
    return {header := {header with content := .text layout}}
  let worker := members.disposer.bind Core.StorageProvider.worker?
  unless worker.all validMember && members.viaField.all validMember &&
      members.paired.all (fun (a,b) => validMember a && validMember b) do
    Frame.invalidCodeRow header "quote each hyphenated name after via or paired with backticks"
  let body ← if fields.isEmpty then complete header members.fields initial
    else if members.fields.isEmpty then pure fields.reverse
    else header.problem s!"put {kind} fields on the header or in an indented block"
  let settings := header.words.take (header.words.length - members.fields.length - members.derives.length)
  let settings := if members.allocator.isSome || members.disposer.isSome || members.viaField.isSome || members.paired.isSome then
      settings.map labelName else settings
  let settings := if members.alignment.isSome then settings.map number.decimal else settings
  -- Early indices need case names before staged field sources are available.
  let body ← if kind == "variant" && !indexOnly then
      (variantBody header body defaultType codes).run' (initial ++ sites.reverse)
    else pure body
  let body := if body.any (·.front == '`') then body.map fieldName else body
  if indexOnly then return {header := {header with content := .text (settings ++ body)}}
  let derives := members.derives ++ traits
  completeHeader header (settings ++ if derives.isEmpty then body else body ++ derives)

def indentedProduct (file : Option String) (text : String) (first : Nat) (defaults : Frame.PlaceTypes)
    (codes : Frame.Codes := {}) (indexOnly := false) (route? : Option TypeLookup := none)
    (spread? : SpreadLookup := fun _ _ => none) : Except String Declaration := do
  let (start,after) ← Rows.grouped (file.getD "<source>") (({number := first - 1} : Cursor).row text)
  let raw := lineTokens start.slice
  let (exported,words) := nominalHeader raw
  if raw[if exported then 1 else 0]? == some "private" then
    failAt (file.getD "<source>") (Site.atPosition first 1) "S_SYNTAX"
      "omit pub for a local type name. Use opaque record or opaque variant to hide its representation."
  let route? := lexicalTypes route? text.toSubstring
  let (words,route?,sources) ← match route?,recordModifiers words with
    | _,(_,_, "packed" :: _) => pure (words,none,[])
    | some bind,(_,_,kind :: name :: tail) => do
      let route := withParameters bind start (productName kind name)
      let (typed,sources) ← memberTypes (some route) (file.getD "<source>") kind start raw
        (raw.length-tail.length) (after.number != first) spread?
      pure ((nominalHeader typed).2,some route,sources)
    | _,_ => pure (words,none,[])
  let d ← productDeclaration ⟨first,words,file,1⟩ after text defaults codes indexOnly route? spread? sources
  return {d with exported}

end Vive.Source.Headers
