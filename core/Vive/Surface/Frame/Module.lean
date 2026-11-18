-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.Statements
import Lean.Data.Json.Parser

namespace Vive.Surface.Frame

def Declaration.lower (d : Declaration) (path : String) (file : Option String) : Except String Source.Declaration := do
  Frame.lower path file {header := d.header, procedure := some d.procedure} d.body

private def trivia (s : String) (pos : String.Pos) : String.Pos := Id.run do
  let mut p := pos
  while !s.atEnd p do
    if (s.get p).isWhitespace then p := s.next p
    else if s.get p == '#' || (s.get p == '/' && s.get (s.next p) == '/') then
      p := ⟨Source.lineEnd s p.byteIdx⟩
    else if s.get p == '/' && s.get (s.next p) == '*' then
      p := s.next (s.next p)
      while !s.atEnd p && !(s.get p == '*' && s.get (s.next p) == '/') do p := s.next p
      if !s.atEnd p then p := s.next (s.next p)
    else break
  return p

/-- A Core frame declaration may itself be named `module`. The semicolon
    distinguishes the Surface preamble from that declaration. -/
private def preambleName? (s : String) : Option String := Id.run do
  let mut pos := trivia s 0
  for keyword in ["frame","module"] do
    for c in keyword.toList do
      if s.atEnd pos || s.get pos != c then return none
      pos := s.next pos
    if (s.get pos).isAlphanum || s.get pos == '_' then return none
    pos := trivia s pos
  let start := pos
  while !s.atEnd pos && ((s.get pos).isAlphanum || s.get pos == '_' || s.get pos == '.') do pos := s.next pos
  unless pos != start && s.get (trivia s pos) == ';' do return none
  return some (s.extract start pos)

def isModule (source : String) := (preambleName? source).isSome

def moduleName (path source : String) : Except String String :=
  match preambleName? source with
  | some name => pure name
  | none => failAt path (Site.atPosition 1 1) "S_SYNTAX" "expected a frame module preamble"

private def stringValue (t : Token) (raw : String) : Parse String := do
  match (Lean.Json.parse raw).bind Lean.Json.getStr? with
  | .ok s => return s
  | .error _ => Surface.syntaxError t "expected a quoted string"

private def declarationLine (file : Option String) (at_ : Token) (words : List String) : Source.Line :=
  ⟨at_.line,words,file,at_.column⟩

private def dataDeclaration (file : Option String) (modifier : List String) : Parse Source.Declaration := do
  let head ← Surface.peek
  if head.text == "import" && (← Surface.peekAt 1).text != "(" then
    discard Surface.take
    let t ← Surface.peek
    let dep ← parseWord ["as",";"]
    let dep ← if dep.startsWith "\"" then stringValue t dep else pure dep
    let alias ← if ← Surface.accept "as" then pure ["as",← parseWord [";"]] else pure []
    Surface.expect ";"
    return {header := declarationLine file head (["import",dep] ++ alias)}
  let op ← parseWord ["("]
  let args ← parseArguments
  let args ← match op,args with
    | "import",[dep] => if dep.startsWith "\"" then pure [← stringValue head dep] else pure args
    | _,_ => pure args
  let header := declarationLine file head (modifier ++ op :: args)
  if ← Surface.accept ";" then return {header}
  Surface.expect "{"
  let mut body := #[]
  while !(← Surface.accept "}") do
    let t ← Surface.peek
    let tag ← parseWord ["("]
    let args ← parseArguments
    Surface.expect ";"
    let words ← match op,tag,args with
      | "table","row",xs => pure xs
      | "asm","assembly",[line] => pure ["|",← stringValue t line]
      | _,_,_ => pure (tag :: args)
    body := body.push (declarationLine file t words)
  return {header,body}

/-- Keep located procedure tokens until the loader has bound the file's imports.
    Package admission may remove logical import declarations, so identify each
    body by its declaration site. -/
structure Pending where
  unit : Source.Module
  bodies : Std.HashMap (Nat × Nat) (Array Token)
  deriving Inhabited

def readModule (path source : String) (file : Option String := none) : Except String (String × Pending) := do
  let run : Parse (String × Pending) := do
    Surface.expect "frame"
    Surface.expect "module"
    let name ← Surface.reference
    Surface.expect ";"
    let mut declarations : Array Source.Declaration := #[]
    let mut bodies := {}
    while (← Surface.peek).text != "<eof>" do
      let modifier ← if ← Surface.accept "private" then pure ["private"] else if ← Surface.accept "policy" then pure ["policy"] else pure []
      if (← Surface.peek).text == "proc" then
        let d ← Frame.parseDeclaration path file
        let header := {d.header with words := modifier ++ d.header.words}
        declarations := declarations.push {header,procedure := some d.procedure}
        bodies := bodies.insert (header.number,header.column) d.body
      else
        let mut d ← dataDeclaration file modifier
        if d.words.head? == some "foreign" then
          let binding ← liftM d.foreignBinding
          d := {d with procedure := some binding.procedure}
        declarations := declarations.push d
    return (name.text, ⟨{file,declarations}, bodies⟩)
  return (← Pass.finish run {path,tokens := ← lexFrame path source 1}).1

end Vive.Surface.Frame
