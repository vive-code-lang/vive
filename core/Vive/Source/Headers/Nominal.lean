-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Bodies.Dispatch
import Vive.Source.Rows.Tokens
import Vive.Surface.Frame.Family.Header
import Vive.Surface.Frame.Scalar
import Vive.Surface.Syntax.Bounds
import Vive.Core.Syntax.Alternatives

/-! Expand each nominal header once into fields or ordered cases.
    Staged projection and body admission use the same reader. -/
namespace Vive.Source.Headers
open Surface hiding Cursor
open Rows (Cursor Row foldWords)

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
    let k := memberName k.trim
    unless Identifier.valid k true do header.problem "expected a field name in derive zero"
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
      let name := labelPath raw
      let suffix := word.drop (2 + raw.length)
      unless Frame.Codes.familyName name true && suffix.length > 1 do line.problem "expected ..Collection:Type"
      let pending ← get
      let codes := pending.head?.join.getD codes
      set pending.tail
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
    FieldReader (List String) := do
  let fields ← spreadFields line codes (initializedFields words ty)
  return ty.elim fields (fun t => RecordMembers.defaultGroup t true fields)

/-- The case name never receives a payload type or initializer. -/
private def variantBody (line : Line) (words : List String) (defaultType : Option String) (codes : Frame.Codes) :
    FieldReader (List String) := do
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

def memberType (route : TypeLookup) (path ty : String) (line start : Nat) : Except String String := do
  let site := Site.atPosition line start
  let bound ← if ty.any (fun c => c == '<' || c == '[' || c == '&' || c == '@' || c == '`') then do
    let ts ← lex path ty line
    let args := ts.pop.map fun t =>
      if t.line != line then t else {t with toSite := Site.atPosition line (start + t.column - 1)}
    discard <| Pass.finish (Parser.checkTypeWords args 0 args.size) {path,tokens := args}
    pure (bindTypeNames route args.toList)
    else pure ((route site ty).elim (.error (site.token ty)) .ok)
  match bound with
  | .ok name => return name
  | .error t => failAt path t.toSite "S_SYNTAX" s!"'{t.text}' is not in the template's defining scope"

/-- Bind before completing a group or flattening an indented declaration.
    Each type atom still has the column of its own template argument. -/
private def memberTypes (route? : Option TypeLookup) (path kind : String)
    (row : Row) (words : List String) (skip := 0) (grouped := false)
    (spread? : SpreadLookup := fun _ _ => none) : Except String (List String × Sources) := do
  let some route := route? | return (words,[])
  let (_,result,sources) ← foldWords row words grouped ("",[],[]) fun (previous,out,sources) i line col w => do
    let sources := if spread w then
        spread? (Site.atPosition line (col+2)) (labelPath (spreadName w)) :: sources
      else sources
    let rhs := (kind == "type" && previous == "=") ||
      (kind != "proc" && previous == "anchored" && !w.contains ':')
    unless i >= skip && w.front != '@' && (rhs || w.contains ':') do return (w,w::out,sources)
    let offset := if rhs then 0 else (w.takeWhile (· != ':')).length + 1
    if offset >= w.length then return (w,w::out,sources)
    let ty := (w.drop offset).takeWhile (· != '=')
    let bound ← if kind == "proc" && ty == "vacant" then pure ty else memberType route path ty line (col + offset)
    let updated := if bound == ty then w else w.take offset ++ bound ++ w.drop (offset + ty.length)
    return (w,updated::out,sources)
  return (result.reverse,sources.reverse)

/-- Adjacent typed slots can come from different lexical scopes.
    Keep each outer comma so the word reader retains the next column. -/
private def physicalWords (r : Row) :=
  let ws := lineTokens r.slice
  if ws.contains "(" then ws.flatMap Signature.groupWords else ws

/-- Each storage field owns an annotation. Keep the full row, including
    visibility, until the word reader has recovered each type's site. -/
def layoutHeader (route? : Option TypeLookup) (r : Row) (line : Line) : Except String Line := do
  let skip := if line.words.head? == some "pub" then 3 else 2
  let (words,_) ← memberTypes route? (line.file.getD "<source>") "proc" r line.words skip
  return {line with content := .text words}

/-- Both physical passes see the same annotations before grouping formals. -/
def physicalHeader (route? : Option TypeLookup) (r : Row) (line : Line) : Except String Line := do
  let some route := route? | return line
  let d : Declaration := {header := line}
  if d.words.head? == some "frame" then return ← layoutHeader (some route) r line
  unless d.words.head?.any (["proc","extern","method","asm"].contains ·) do return line
  let raw := physicalWords r
  let before := raw.takeWhile fun w => w != "in" && w != "("
  let name := (before.find? (·.contains '<')).getD ""
  let (words,_) ← memberTypes (some (withParameters route r name)) (line.file.getD "<source>")
    "proc" r raw before.length (r.slice.contains '\n')
  return {line with content := .text (visibleHeader words)}

/-- Recover the site of each physical marker, including adjacent
    typed groups. The raw parser has already checked their spelling. -/
def rawFrames (route? : Option TypeLookup) (path : String) (r : Row)
    (parsed : Except String Procedure) : Except String Procedure := do
  let some route := route? | parsed
  let p ← parsed
  unless p.frame.hasGroups do return p
  let keys ← foldWords r (physicalWords r) (r.slice.contains '\n') #[] fun keys _ line col w => do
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
  return {p with frame := bind.run' 0}

/-- Brackets on a packed field hold a byte offset. -/
private def packedOffset (field : String) : String := Id.run do
  unless field.endsWith "]" do return field
  let [head,n] := (field.dropRight 1).splitOn "[" | return field
  return head ++ "[" ++ number.decimal n ++ "]"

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
    (defaultType : Option String) (codes : Frame.Codes) (indexOnly : Bool) (route? : Option TypeLookup)
    (spread? : SpreadLookup) (initial : Sources) : Except String Declaration := do
  let (hidden,mobile,head) := recordModifiers header.words
  let kind :: raw :: rest := head | header.problem "expected a nominal declaration"
  let name := productName kind raw
  let header := if name == raw then header else
    {header with content := .text (header.words.set (header.words.length-rest.length-1) name)}
  if kind == "type" && rest.head? == some "packed" then
    header.problem s!"write 'packed {name}' to declare a wire layout"
  if kind == "packed" && (hidden || mobile) then
    header.problem "a packed layout describes borrowed bytes and has no product permissions"
  let complete (line : Line) (words : List String) (sources : Sources) := do
    unless ["record","resource"].contains kind do return words
    if words.head? == some "vtable" || words matches ["dynamic",_] then return words
    (fieldGroup line words defaultType codes).run' sources
  let (fields,traits,arms) ← Rows.foldM text (fun r (state : Array String × List String × List Sources) => do
    let path := header.file.getD "<source>"
    let (input,stop) ← Rows.grouped path r
    let skip := r.after.extent stop
    let (words,sources) ← memberTypes route? path kind input (nominalTokens input.slice) 0 (stop.number != r.number) spread?
    let word :: _ := words | return (state,skip)
    let line : Line := ⟨r.number,words,header.file,1⟩
    unless state.2.1.isEmpty do line.problem "derive must end the product"
    if word == "derive" then return ((state.1,words,state.2.2),skip)
    if kind == "variant" then
      if words.contains "|" then line.problem "put each variant case on its own indented line"
      let marker := if state.1.isEmpty then "=" else "|"
      let arms := if sources.isEmpty then state.2.2 else sources :: state.2.2
      return ((state.1.push marker ++ words.toArray,[],arms),skip)
    if declarationWord word then
      line.problem "expected fields, indent only members of the product"
    let words ← complete line words sources
    unless words.getLast!.contains ':' && (RecordMembers.expand [] [] (RecordMembers.selections words).1).isSome do
      line.problem "expected a complete typed field group on this line"
    return ((state.1 ++ words.toArray,[],[]),skip)) start (#[],[],[])
  if kind == "packed" then
    unless traits.isEmpty do header.problem "a packed layout describes borrowed bytes"
    let layout := ["type",name,"packed"] ++ (rest ++ fields.toList).map (packedOffset ∘ fieldName)
    return {header := {header with content := .text layout}}
  let members := recordMembers rest labelName
  if !fields.isEmpty && !members.fields.isEmpty then
    header.problem s!"put {kind} fields on the header or in an indented block"
  let settings := header.words.take (header.words.length - members.fields.length - members.derives.length)
  let settings := if members.allocator.isSome || members.disposer.isSome || members.viaField.isSome || members.paired.isSome then
      settings.map labelName else settings
  let settings := if members.alignment.isSome then settings.map number.decimal else settings
  let body := (← complete header members.fields initial) ++ fields.toList
  let body := if body.any (·.front == '`') then body.map fieldName else body
  -- Early indices need case names before staged field sources are available.
  if indexOnly then return {header := {header with content := .text (settings ++ body)}}
  let body ← if kind == "variant" then
      (variantBody header body defaultType codes).run' (initial ++ arms.reverse.flatten)
    else pure body
  completeHeader header (settings ++ body ++ members.derives ++ traits)

def indentedProduct (file : Option String) (text : String) (first : Nat) (defaultType : Option String)
    (codes : Frame.Codes := {}) (indexOnly := false) (route? : Option TypeLookup := none)
    (spread? : SpreadLookup := fun _ _ => none) : Except String Declaration := do
  let (start,after) ← Rows.grouped (file.getD "<source>") (({number := first - 1} : Cursor).row text)
  let raw := nominalTokens start.slice
  let (exported,words) := nominalHeader raw
  if raw[if exported then 1 else 0]? == some "private" then
    failAt (file.getD "<source>") (Site.atPosition first 1) "S_SYNTAX"
      "omit pub for a local type name. Use opaque record or opaque variant to hide its representation."
  let (words,route?,sources) ← match route?,recordModifiers words with
    | _,(_,_, "packed" :: _) => pure (words,none,[])
    | some bind,(_,_,kind :: name :: tail) => do
      let route := withParameters bind start (productName kind name)
      let (typed,sources) ← memberTypes (some route) (file.getD "<source>") kind start raw (raw.length-tail.length) (after.number != first) spread?
      pure ((nominalHeader typed).2,some route,sources)
    | _,_ => pure (words,none,[])
  let d ← productDeclaration ⟨first,words,file,1⟩ after text defaultType codes indexOnly route? spread? sources
  return {d with exported}

end Vive.Source.Headers
