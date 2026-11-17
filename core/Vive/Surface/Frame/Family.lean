-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import Vive.Core.ByteLiterals

namespace Vive.Surface.Frame

structure Family where
  names : Array String
  rows : Array (Array String)

def familyHeader : Parse Family := do
  Surface.expect "static"; Surface.expect "for"
  let mut names := #[]
  let tuple ← Surface.accept "("
  repeat
    names := names.push (← Surface.identifier).text
    if !tuple || !(← Surface.accept ",") then break
  if tuple then Surface.expect ")"
  unless Vive.allDistinct names.toList do Surface.syntaxError (← Surface.peek) "duplicate family parameter"
  Surface.expect "in"; Surface.expect "["
  let mut rows := #[]
  unless ← Surface.accept "]" do
    repeat
      if tuple then Surface.expect "("
      let mut row := #[]
      for i in [:names.size] do
        if i > 0 then Surface.expect ","
        let t ← Surface.take
        if t.text.startsWith "\"" then
          if let .error e := Core.ByteLiterals.decode t.text then Surface.syntaxError t e
          row := row.push t.text
        else if Identifier.valid t.text then
          let mut symbol := t.text
          while ← Surface.accept "." do
            symbol := symbol ++ "." ++ (← Surface.identifier).text
          row := row.push symbol
        else if t.text.front.isDigit then row := row.push t.text
        else Surface.syntaxError t "expected a symbol, integer, or byte literal"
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

structure Expansion where
  source : String
  origins : Array Nat

/-- Each expanded declaration is parsed normally; map its instruction and
    header locations back to the template before returning the module. -/
def expandFamilies (path source : String) : Except String (Option Expansion) := do
  let mut rows := #[]
  let mut origins := #[]
  let lines := (source.splitOn "\n").toArray
  let mut expanded := false
  let mut i := 0
  while h : i < lines.size do
    let line := lines[i]
    if !line.startsWith "static for " then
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
      let some initial := content.find? (!·.trim.isEmpty) | failAt path (Site.atPosition first 1) "S_SYNTAX" "empty declaration family"
      let indent := initial.length - initial.trimLeft.length
      for values in f.rows do
        let bindings := Std.HashMap.ofList (f.names.toList.zip values.toList)
        for j in [first:i] do
          let body := lines[j]!
          if !body.trim.isEmpty && body.length-body.trimLeft.length < indent then
            failAt path (Site.atPosition (j+1) 1) "S_SYNTAX" "inconsistent family indentation"
          rows := rows.push (instantiate (body.drop indent) bindings)
          origins := origins.push (j+1)
  return if expanded then some ⟨String.intercalate "\n" rows.toList,origins⟩ else none

end Vive.Surface.Frame
