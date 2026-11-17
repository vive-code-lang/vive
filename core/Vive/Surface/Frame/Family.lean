-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import Vive.Core.ByteLiterals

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
    return symbol
  if t.text.front.isDigit then return t.text
  Surface.syntaxError t "expected a symbol, integer, or byte literal"

private def parameters (tuple : Bool) : Parse (Array String) := do
  let mut names := #[]
  repeat
    names := names.push (← Surface.identifier).text
    if !tuple || !(← Surface.accept ",") then break
  if tuple then Surface.expect ")"
  unless Vive.allDistinct names.toList do Surface.syntaxError (← Surface.peek) "duplicate family parameter"
  return names

def familyHeader : Parse Family := do
  Surface.expect "static"; Surface.expect "for"
  let tuple ← Surface.accept "("
  let names ← parameters tuple
  Surface.expect "in"; Surface.expect "["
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

/-- Substitute only complete authored identifiers and explicit {name}
    interpolations. Quoted bytes, comments and assembly text retain their bytes. -/
private partial def instantiate (row : String) (bindings : Std.HashMap String String) : String := Id.run do
  if row.trimLeft.startsWith "|" then return row
  let mut out := ""
  let mut i : String.Pos := 0
  while !row.atEnd i do
    let start := i
    let c := row.get i
    i := row.next i
    if c == '#' || (c == '/' && row.get i == '/') then return out ++ row.extract start row.endPos
    if c == '"' || c == '`' then
      while !row.atEnd i do
        let ch := row.get i
        i := row.next i
        if ch == c then break
        if ch == '\\' && !row.atEnd i then i := row.next i
      out := out ++ row.extract start i
    else if c.isAlpha || c == '_' then
      while !row.atEnd i && ((row.get i).isAlphanum || row.get i == '_') do i := row.next i
      let name := row.extract start i
      out := out ++ bindings.getD name name
    else if c == '{' then
      let first := i
      while !row.atEnd i && ((row.get i).isAlphanum || row.get i == '_') do i := row.next i
      if row.get i == '}' && bindings.contains (row.extract first i) then
        out := out ++ bindings.get! (row.extract first i)
        i := row.next i
      else out := out ++ row.extract start i
    else out := out.push c
  return out

structure DeclarationFamily where
  parameters : Array String
  body : Array String
  file : String
  firstLine : Nat
  indent : Nat

abbrev DeclarationFamilies := Std.HashMap String DeclarationFamily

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

/-- A declaration family contributes code only when instantiated in a module.
    Its parameters occupy complete symbols or explicit name interpolations. -/
def declarationFamilies (path source : String) : Except String DeclarationFamilies := do
  let lines := (source.splitOn "\n").toArray
  let mut families := {}
  let mut i := 0
  while i < lines.size do
    let header := lines[i]!
    i := i+1
    unless header.startsWith "family " do continue
    let read := do
      Surface.expect "family"
      let n ← Surface.identifier
      Surface.expect "("
      let args ← parameters true
      Surface.expect "<eof>"
      return (n,args)
    let ((n,args),_) ← Pass.finish read {path,tokens := ← lexFrame path header i}
    if families.contains n.text then failAt path n.toSite "S_SYNTAX" s!"duplicate family '{n.text}'"
    let stop := bodyEnd lines i
    let body := lines.extract i stop
    let indent ← bodyIndent path (i+1) body
    -- Dependencies and new family definitions are top-level module items. A
    -- family supplies declarations using the caller's existing lexical scope.
    for j in [:body.size] do
      let line := (body[j]!.drop indent)
      if ["import ","family ","instantiate ","static for "].any line.startsWith then
        failAt path (Site.atPosition (i+j+1) 1) "S_SYNTAX" "expected declarations in a family body"
    families := families.insert n.text ⟨args,body,path,i+1,indent⟩
    i := stop
  return families

private def application (path line : String) (number : Nat) (families : DeclarationFamilies) : Except String (DeclarationFamily × Std.HashMap String String) := do
  let read := do
    Surface.expect "instantiate"
    let name ← Surface.identifier
    let some family := families[name.text]? | Surface.syntaxError name s!"unknown declaration family '{name.text}'"
    Surface.expect "("
    let mut bindings := {}
    for i in [:family.parameters.size] do
      if i > 0 then Surface.expect ","
      bindings := bindings.insert family.parameters[i]! (← familyValue)
    Surface.expect ")"; Surface.expect "<eof>"
    return (family,bindings)
  return (← Pass.finish read {path,tokens := ← lexFrame path line number}).1

structure Expansion where
  source : String
  origins : Array Nat
  templates : Std.HashMap Nat (String × Nat) := {}

/-- Each expanded declaration is parsed normally; map its instruction and
    header locations back to the template before returning the module. -/
def expandFamilies (path source : String) (imports : DeclarationFamilies := {}) : Except String (Option Expansion) := do
  let mut rows := #[]
  let mut origins := #[]
  let lines := (source.splitOn "\n").toArray
  let families ← if lines.any (·.startsWith "family ") then do
    let own ← declarationFamilies path source
    pure (own.fold (fun env n f => env.insert n f) imports)
    else pure imports
  let mut templates := {}
  let mut expanded := false
  let mut i := 0
  while h : i < lines.size do
    let line := lines[i]
    if line.startsWith "family " then
      expanded := true
      i := bodyEnd lines (i+1)
    else if line.startsWith "instantiate " then
      let (family,bindings) ← application path line (i+1) families
      for j in [:family.body.size] do
        templates := templates.insert rows.size (family.file,family.firstLine+j)
        origins := origins.push (i+1)
        rows := rows.push (instantiate (family.body[j]!.drop family.indent) bindings)
      expanded := true
      i := i+1
    else if !line.startsWith "static for " then
      rows := rows.push line; origins := origins.push (i+1); i := i+1
    else
      let lineNumber := i+1
      let mut tokens ← lexFrame path line lineNumber
      if tokens[tokens.size-2]?.any (·.text == "[") then
        i := i+1
        while i < lines.size && !lines[i]!.trimLeft.startsWith "]" do i := i+1
        if i == lines.size then failAt path (Site.atPosition lineNumber 1) "S_SYNTAX" "unterminated family rows"
        let header := String.intercalate "\n" (lines.extract (lineNumber-1) (i+1)).toList
        tokens ← lexFrame path header lineNumber
      let (f,_) ← Pass.finish (familyHeader <* Surface.expect "<eof>") {path,tokens}
      expanded := true
      let first := i+1
      i := first
      while i < lines.size && (lines[i]!.trim.isEmpty || lines[i]!.front.isWhitespace) do i := i+1
      let content := lines.extract first i
      let indent ← bodyIndent path (first+1) content
      for values in f.rows do
        let bindings := Std.HashMap.ofList (f.names.toList.zip values.toList)
        for j in [first:i] do
          let body := lines[j]!
          rows := rows.push (instantiate (body.drop indent) bindings)
          origins := origins.push (j+1)
  return if expanded then some ⟨String.intercalate "\n" rows.toList,origins,templates⟩ else none

end Vive.Surface.Frame
