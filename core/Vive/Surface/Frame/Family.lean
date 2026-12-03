-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import Vive.Surface.Frame.CodeColumns
import Vive.Core.ByteLiterals
import Vive.Surface.Frame.Substitution
import Vive.Source.Comments
import ViveCodeLookup

namespace Vive.Surface.Frame

structure Family where
  names : Array String
  rows : Array (Array String)

private def familyValue : Parse String := do
  let t ← Surface.take
  if t.text.startsWith "\"" then
    if let .error e := Core.ByteLiterals.decode t.text then Surface.syntaxError t e
    return t.text
  if Identifier.valid t.text then
    let mut symbol := t.text
    while ← Surface.accept "." do symbol := symbol ++ "." ++ (← Surface.identifier).text
    if ← Surface.accept ":" then
      Surface.expect ":"
      symbol := symbol ++ "::" ++ (← Surface.take).text
    return symbol
  -- An enclosing static row may forward an already qualified code.
  if t.text.front.isDigit || (Codes.qualified? t.text).isSome then return t.text
  Surface.syntaxError t "expected a symbol, integer, or byte literal"

private def parameters (tuple : Bool) : Parse (Array String) := do
  let mut names := #[]
  repeat
    names := names.push (← Surface.identifier).text
    if !tuple || !(← Surface.accept ",") then break
  if tuple then Surface.expect ")"
  unless Vive.allDistinct names.toList do Surface.syntaxError (← Surface.peek) "duplicate family parameter"
  return names

def familyHeader (scope : Option Codes) : Parse Family := do
  Surface.expect "static"; Surface.expect "for"
  let tuple ← Surface.accept "("
  let names ← parameters tuple
  Surface.expect "in"
  if let some codes := scope then
    unless (← Surface.peek).text == "[" do
      let group ← Surface.identifier
      if tuple then Surface.syntaxError group "a code family binds one name"
      let some rows := codes.group? group.text
        | Surface.syntaxError group s!"unknown code family '{group.text}'"
      return ⟨names,rows.members.map fun (name,_) => #[name]⟩
  Surface.expect "["
  let mut rows := #[]
  unless ← Surface.accept "]" do
    repeat
      if tuple then Surface.expect "("
      let mut row := #[]
      for i in [:names.size] do
        if i > 0 then Surface.expect ","
        row := row.push (← familyValue)
      if tuple then Surface.expect ")"
      rows := rows.push row
      if ← Surface.accept "]" then break
      Surface.expect ","
  return ⟨names,rows⟩

private def nameChar (c : Char) := c.isAlphanum || c == '_'

private def instantiate (row : String) (bindings : Std.HashMap String String) : String :=
  (Substitution.scan row bindings 0 0 ⟨"",{number := 0}⟩).text

/-- A procedure body is already tokenized. Rejoin adjacent pieces of an
    interpolated name once, before expanding rows that can change their width. -/
def rowTemplate (tokens : Array Token) : Array Token := Id.run do
  unless tokens.any (·.text == "{") do return tokens
  let adjacent := fun (i : Nat) => tokens[i+1]?.any fun t =>
    t.line == tokens[i]!.line && t.column == tokens[i]!.column + tokens[i]!.text.length
  let hole := fun (i : Nat) => tokens[i]!.text == "{" && adjacent i &&
    Identifier.valid tokens[i+1]!.text && adjacent (i+1) && tokens[i+2]!.text == "}"
  let mut body := #[]
  let mut i := 0
  while h : i < tokens.size do
    let t := tokens[i]
    if !hole i && !(adjacent i && hole (i+1) && Identifier.valid t.text) then
      body := body.push t
      i := i+1
      continue
    let mut text := ""
    repeat
      if hole i then
        text := text ++ "{" ++ tokens[i+1]!.text ++ "}"
        i := i+3
      else
        text := text ++ tokens[i]!.text
        i := i+1
      unless adjacent (i-1) && (hole i || tokens[i]!.text.toSubstring.all nameChar) do break
    body := body.push {t with text}
  return body

def bindName (bindings : Std.HashMap String String) (name : String) : String :=
  if name.contains '{' then instantiate name bindings else bindings.getD name name

/-- Only an explicit |> row interpolates assembly. Do not tokenize macros,
    operands, registers or comments as Vive identifiers. -/
private def expandLine (file : String) (origin : RowOrigin) (row : String) (indent : Nat)
    (bindings : Std.HashMap String String) (pad := "") : Except String ExpandedRow := do
  let body := row.toSubstring.trimLeft
  let some asm := body.dropPrefix? "|>".toSubstring
    | return Substitution.instantiate origin row indent bindings pad
  let spaces := row.extract 0 body.startPos
  let start := (ExpandedRow.mk "" origin).replace indent pad
  let mut out := ({start with text := start.text ++ spaces.drop indent} : ExpandedRow).replace 2 "|"
  let mut i := asm.startPos
  while !row.atEnd i do
    let c := row.get i
    i := row.next i
    if c != '{' then
      out := {out with text := out.text.push c}
      continue
    let first := i
    i := row.nextWhile nameChar i
    let name := row.extract first i
    if row.get i != '}' || !Identifier.valid name then
      out := {out with text := out.text.push '{' ++ name}
      continue
    let site := Site.atPosition origin.number (row.extract 0 first).length
    let some value := bindings[name]? |
      failAt file site "S_SYNTAX" s!"unknown assembly parameter '{name}'"
    unless Identifier.valid value || value.front.isDigit do
      failAt file site "S_SYNTAX" s!"assembly parameter '{name}' needs an integer or identifier"
    out := out.replace (name.length+2) value
    i := row.next i
  return out

structure DeclarationFamily where
  parameters : Array String
  body : Array String
  file : String
  firstLine : Nat
  indent : Nat
  statements : Bool
  arithmetic : Source.WordArithmetic

abbrev DeclarationFamilies := Std.HashMap String DeclarationFamily

def arithmeticMode? (line : Substring) : Option Source.WordArithmetic :=
  if (line.dropPrefix? "arithmetic ".toSubstring).isNone then none else
    match Source.lineTokens line with
    | ["arithmetic", "checked"] => some .checked
    | ["arithmetic", "wrapping"] => some .wrapping
    | _ => none

private def modeLine : Source.WordArithmetic → String
  | .checked => "arithmetic checked"
  | .wrapping => "arithmetic wrapping"

private def bodyEnd (lines : Array String) (first : Nat) : Nat := Id.run do
  let mut stop := first
  while stop < lines.size && (lines[stop]!.trim.isEmpty || lines[stop]!.front.isWhitespace) do stop := stop+1
  return stop

private def bodyIndent (path : String) (first : Nat) (body : Array String) : Except String Nat := do
  let some initial := body.find? (!·.trim.isEmpty) | failAt path (Site.atPosition first 1) "S_SYNTAX" "empty declaration family"
  let indent := initial.length - initial.trimLeft.length
  for j in [:body.size] do
    let line := body[j]!
    if !line.trim.isEmpty && line.length-line.trimLeft.length < indent then
      failAt path (Site.atPosition (first+j) 1) "S_SYNTAX" "inconsistent family indentation"
  return indent

private structure StaticBlock where
  family : Family
  first : Nat
  stop : Nat
  indent : Nat

private def staticBlock (path : String) (lines : Array String) (start : Nat) :
    Except String StaticBlock := do
  let mut i := start
  let line := lines[i]!
  let lineNumber := i+1
  let mut tokens ← lexFrame path line lineNumber
  if tokens[tokens.size-2]?.any (·.text == "[") then
    i := i+1
    while i < lines.size && !lines[i]!.trimLeft.startsWith "]" do i := i+1
    if i == lines.size then failAt path (Site.atPosition lineNumber 1) "S_SYNTAX" "unterminated family rows"
    let header := String.intercalate "\n" (lines.extract (lineNumber-1) (i+1)).toList
    tokens ← lexFrame path header lineNumber
  let (f,_) ← Pass.finish (familyHeader none <* Surface.expect "<eof>") {path,tokens}
  let first := i+1
  let stop := bodyEnd lines first
  let indent ← bodyIndent path (first+1) (lines.extract first stop)
  return ⟨f,first,stop,indent⟩

/-- Only the last generated arithmetic directive affects subsequent definitions.
    A template can substitute the directive name as well as its argument. -/
private def StaticBlock.arithmetic? (block : StaticBlock) (lines : Array String) :
    Option Source.WordArithmetic := Id.run do
  let mut candidates := []
  for j in [block.first:block.stop] do
    let row := lines[j]!.drop block.indent
    let head := row.takeWhile (· != ' ')
    if head == "arithmetic" || block.family.names.contains head || head.contains '{' then
      candidates := row :: candidates
  if candidates.isEmpty then return none
  for values in block.family.rows.reverse do
    let bindings := Std.HashMap.ofList (block.family.names.toList.zip values.toList)
    for row in candidates do
      if let some mode := arithmeticMode? (instantiate row bindings).toSubstring then return some mode
  return none

private def collectFamilies (path : String) (lines : Array String) (hidden : Std.HashSet Nat) :
    Except String DeclarationFamilies := do
  let mut families := {}
  let mut arithmetic := Source.WordArithmetic.checked
  let mut i := 0
  while i < lines.size do
    if hidden.contains (i+1) then
      i := i+1
      continue
    let header := lines[i]!
    if header.startsWith "static for " then
      let block ← staticBlock path lines i
      arithmetic := (block.arithmetic? lines).getD arithmetic
      i := block.stop
      continue
    arithmetic := (arithmeticMode? header.toSubstring).getD arithmetic
    i := i+1
    let statements := header.startsWith "fragment "
    unless statements || header.startsWith "family " do continue
    let read := do
      Surface.expect (if statements then "fragment" else "family")
      let n ← Surface.identifier
      Surface.expect "("
      let args ← if ← Surface.accept ")" then pure #[] else parameters true
      Surface.expect "<eof>"
      return (n,args)
    let ((n,args),_) ← Pass.finish read {path,tokens := ← lexFrame path header i}
    if families.contains n.text then failAt path n.toSite "S_SYNTAX" s!"duplicate family '{n.text}'"
    let stop := bodyEnd lines i
    let body := lines.extract i stop
    let indent ← bodyIndent path (i+1) body
    for j in [:body.size] do
      let line := body[j]!.drop indent
      if ["import ","family ","fragment ","instantiate "].any line.startsWith ||
          (!statements && line.startsWith "static for ") then
        failAt path (Site.atPosition (i+j+1) 1) "S_SYNTAX" "unexpected module directive in a template"
    families := families.insert n.text ⟨args,body,path,i+1,indent,statements,arithmetic⟩
    i := stop
  return families

/-- A declaration family contributes code only when instantiated in a module.
    Its parameters occupy complete symbols or explicit name interpolations. -/
def declarationFamilies (path source : String) : Except String DeclarationFamilies :=
  collectFamilies path (source.splitOn "\n").toArray (Source.Comments.hidden source)

private def application (path line : String) (number : Nat) (families : DeclarationFamilies) (statements := false) : Except String (String × DeclarationFamily × Std.HashMap String String) := do
  let read := do
    Surface.expect (if statements then "expand" else "instantiate")
    let name ← Surface.identifier
    let some family := families[name.text]? | Surface.syntaxError name s!"unknown declaration family '{name.text}'"
    if family.statements != statements then Surface.syntaxError name "template used in the wrong context"
    Surface.expect "("
    let mut bindings := {}
    for i in [:family.parameters.size] do
      if i > 0 then Surface.expect ","
      bindings := bindings.insert family.parameters[i]! (← familyValue)
    Surface.expect ")"; Surface.expect "<eof>"
    return (name.text,family,bindings)
  return (← Pass.finish read {path,tokens := ← lexFrame path line number}).1

def DeclarationFamily.row (family : DeclarationFamily) (j : Nat)
    (bindings : Std.HashMap String String) (indentation := "") : ExpandedRow :=
  Substitution.instantiate {number := family.firstLine+j, file := some family.file}
    family.body[j]! family.indent bindings indentation

private def DeclarationFamily.expandRow (family : DeclarationFamily) (j : Nat)
    (bindings : Std.HashMap String String) (indentation := "") :=
  expandLine family.file {number := family.firstLine+j, file := some family.file}
    family.body[j]! family.indent bindings indentation

def hasCodeLookup (line : Substring) : Bool :=
  (line.dropPrefix? "codes ".toSubstring).isSome &&
    ((Source.lineTokens line).drop 2).contains "lookup"

private def lookupKeys (d : Source.Declaration) (field : Option String) :
    Except String (Array (Array UInt8 × Nat)) := do
  let codes ← CodeGroup.read d.header (CodeColumns.vocabulary d).body
  let some field := field | return codes.members.map fun (name,n) => (name.toUTF8.data,n)
  let columns ← CodeColumns.columns d id
  let name := d.header.words[1]! ++ "_" ++ field
  let some index := columns.findIdx? (fun c => c.name == name && (c.encoding matches .bytes))
    | d.header.problem s!"lookup requires a bytes column named '{field}'"
  let mut seen : Std.HashSet (Array UInt8) := {}
  let mut keys := #[]
  for row in d.body.extract 1 d.body.size do
    let some raw := row.words[index+1]? | row.problem s!"missing lookup key '{field}'"
    let key ← (Core.ByteLiterals.decode raw).mapError (row.location ++ ": " ++ ·)
    if key.isEmpty then row.problem s!"empty lookup key in '{field}'"
    if seen.contains key then row.problem s!"duplicate lookup key in '{field}'"
    seen := seen.insert key
    keys := keys.push (key,codes.members[keys.size]!.2)
  return keys

/-- Instantiate the ordinary search family beside private tables. Keep the
    original code vocabulary independent of the generated procedure. -/
private def codeLookup (path : String) (lines : Array String) (i : Nat) :
    Except String (Array String) := do
  let header := Source.tokens lines[i]!
  let (operation,field,rest) ← match header.reverse with
    | col :: "by" :: op :: "lookup" :: rest => pure (op,some col,rest)
    | op :: "lookup" :: rest => pure (op,none,rest)
    | _ => failAt path (Site.atPosition (i+1) 1) "S_SYNTAX" "expected lookup NAME [by COLUMN]"
  unless Identifier.valid operation do
    failAt path (Site.atPosition (i+1) 1) "S_SYNTAX" "invalid lookup procedure name"
  let mut members : Array Source.Line := #[]
  for j in [i+1:lines.size] do
    let row := lines[j]!
    let words := Source.tokens row
    if !row.front.isWhitespace && words == ["end"] then break
    if !words.isEmpty then members := members.push ⟨j+1,.text words,some path,1⟩
  let keys ← lookupKeys {header := ⟨i+1,.text header,some path,1⟩,body := members} field
  let group := "_codes_" ++ header[1]!
  let (tables,longest,mask) := CodeLookup.tables group keys
  let families ← declarationFamilies "std/code_lookup.vive" CodeLookup.source
  let some family := families["CodeLookup"]? | throw "missing standard CodeLookup family"
  let bindings := Std.HashMap.ofList (family.parameters.toList.zip [operation,group,toString longest,toString mask])
  let body := (Array.range family.body.size).map fun j => (family.row j bindings).text
  return (tables ++ body).push (String.intercalate " " rest.reverse)

/-- Emit each row together with the template and columns it came from. -/
def expandFamilies (path source : String) (imports : DeclarationFamilies := {}) : Except String (Option Expansion) := do
  let mut rows : Array ExpandedRow := #[]
  let lines := (source.splitOn "\n").toArray
  let hidden := Source.Comments.hidden source
  let defines := fun (s : String) => s.startsWith "family " || s.startsWith "fragment "
  let families ← if lines.any defines then do
    let own ← collectFamilies path lines hidden
    pure (own.fold (fun env n f => env.insert n f) imports)
    else pure imports
  let mut arithmetic := Source.WordArithmetic.checked
  let mut expanded := false
  let mut i := 0
  while h : i < lines.size do
    let line := lines[i]
    if hidden.contains (i+1) then
      rows := rows.push ⟨line,{number := i+1}⟩
      i := i+1
    else if hasCodeLookup line.toSubstring then
      let generated ← codeLookup path lines i
      rows := rows ++ generated.map (fun text => ⟨text,{number := i+1}⟩)
      expanded := true
      i := i+1
    else if defines line then
      expanded := true
      i := bodyEnd lines (i+1)
    else if line.startsWith "instantiate " then
      let (_,family,bindings) ← application path line (i+1) families
      let mut mode := family.arithmetic
      if mode != arithmetic then
        rows := rows.push ⟨modeLine mode,{number := i+1}⟩
      for j in [:family.body.size] do
        let row ← family.expandRow j bindings
        mode := (arithmeticMode? row.text.toSubstring).getD mode
        rows := rows.push row
      if mode != arithmetic then
        rows := rows.push ⟨modeLine arithmetic,{number := i+1}⟩
      expanded := true
      i := i+1
    else if !line.startsWith "static for " then
      arithmetic := (arithmeticMode? line.toSubstring).getD arithmetic
      rows := rows.push ⟨line,{number := i+1}⟩
      i := i+1
    else
      let ⟨f,first,stop,indent⟩ ← staticBlock path lines i
      expanded := true
      i := stop
      for values in f.rows do
        let bindings := Std.HashMap.ofList (f.names.toList.zip values.toList)
        for j in [first:i] do
          let row ← expandLine path {number := j+1} lines[j]! indent bindings
          arithmetic := (arithmeticMode? row.text.toSubstring).getD arithmetic
          rows := rows.push row
  let invokes := fun (row : ExpandedRow) => row.text.front.isWhitespace && row.text.trimLeft.startsWith "expand "
  if rows.any invokes then
    -- Family instantiation changes physical row numbers. Route fragment
    -- calls against the emitted text while retaining each original site.
    let hidden := if expanded then Source.Comments.hidden (Expansion.pack rows).source else hidden
    let mut output := #[]
    for h : j in [:rows.size] do
      let row := rows[j]
      if hidden.contains (j+1) then
        output := output.push row
        continue
      let mut stack := [(row,([] : List String))]
      while !stack.isEmpty do
        let (current,active) := stack.head!
        stack := stack.tail!
        if invokes current then
          expanded := true
          let origin := current.origin
          let file := origin.file.getD path
          let text := current.text
          let remap := LocatedMessage.locate (fun line => if line == origin.number then some origin else none) (some file)
          let (n,fragment,bindings) ← (application file text origin.number families true).mapError remap
          let indentation := text.take (text.length-text.trimLeft.length)
          if active.contains n then
            let col := origin.column (indentation.length+1)
            failAt file (Site.atPosition origin.number col) "S_SYNTAX" s!"recursive statement fragment '{n}'"
          for k in (Array.range fragment.body.size).reverse do
            let part ← fragment.expandRow k bindings indentation
            stack := (part,n::active) :: stack
        else output := output.push current
    rows := output
  return if expanded then some (Expansion.pack rows) else none

end Vive.Surface.Frame
