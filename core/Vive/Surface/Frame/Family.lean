-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Frame.Operands
import Vive.Core.ByteLiterals
import Vive.Surface.Frame.Substitution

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
  let (f,_) ← Pass.finish (familyHeader <* Surface.expect "<eof>") {path,tokens}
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
      candidates := j :: candidates
  if candidates.isEmpty then return none
  for values in block.family.rows.reverse do
    let bindings := Std.HashMap.ofList (block.family.names.toList.zip values.toList)
    for j in candidates do
      let row := Substitution.instantiate {number := j+1} lines[j]! block.indent bindings
      if let some mode := arithmeticMode? row.text.toSubstring then return some mode
  return none

/-- A declaration family contributes code only when instantiated in a module.
    Its parameters occupy complete symbols or explicit name interpolations. -/
def declarationFamilies (path source : String) : Except String DeclarationFamilies := do
  let lines := (source.splitOn "\n").toArray
  let mut families := {}
  let mut arithmetic := Source.WordArithmetic.checked
  let mut i := 0
  while i < lines.size do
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

/-- Emit each row together with the template and columns it came from. -/
def expandFamilies (path source : String) (imports : DeclarationFamilies := {}) : Except String (Option Expansion) := do
  let mut rows : Array ExpandedRow := #[]
  let lines := (source.splitOn "\n").toArray
  let defines := fun (s : String) => s.startsWith "family " || s.startsWith "fragment "
  let families ← if lines.any defines then do
    let own ← declarationFamilies path source
    pure (own.fold (fun env n f => env.insert n f) imports)
    else pure imports
  let mut arithmetic := Source.WordArithmetic.checked
  let mut expanded := false
  let mut i := 0
  while h : i < lines.size do
    let line := lines[i]
    if defines line then
      expanded := true
      i := bodyEnd lines (i+1)
    else if line.startsWith "instantiate " then
      let (_,family,bindings) ← application path line (i+1) families
      let mut mode := family.arithmetic
      if mode != arithmetic then
        rows := rows.push ⟨modeLine mode,{number := i+1}⟩
      for j in [:family.body.size] do
        let row := family.row j bindings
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
          let row := Substitution.instantiate {number := j+1} lines[j]! indent bindings
          arithmetic := (arithmeticMode? row.text.toSubstring).getD arithmetic
          rows := rows.push row
  let invokes := fun (row : ExpandedRow) => row.text.front.isWhitespace && row.text.trimLeft.startsWith "expand "
  if rows.any invokes then
    let mut output := #[]
    for row in rows do
      let mut stack := [(row,([] : List String))]
      while !stack.isEmpty do
        let (current,active) := stack.head!
        stack := stack.tail!
        if invokes current then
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
            stack := (fragment.row k bindings indentation,n::active) :: stack
        else output := output.push current
    return some (Expansion.pack output)
  return if expanded then some (Expansion.pack rows) else none

end Vive.Surface.Frame
