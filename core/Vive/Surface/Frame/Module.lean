-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Procedure
import Vive.Surface.Frame.Declaration
import Vive.Surface.Frame.Statements
import Lean.Data.Json.Parser

namespace Vive.Surface.Frame

def Declaration.lower (d : Declaration) (path : String) (file : Option String) : Except String Source.Declaration := do
  return (← Frame.lower path file {header := d.header, procedure := some d.procedure} d.body)[0]!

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
private def preambleName? (s : String) (framed := true) : Option String := Id.run do
  let mut pos := trivia s 0
  for keyword in (if framed then ["frame","module"] else ["module"]) do
    for c in keyword.toList do
      if s.atEnd pos || s.get pos != c then return none
      pos := s.next pos
    if (s.get pos).isAlphanum || s.get pos == '_' then return none
    pos := trivia s pos
  let start := pos
  while !s.atEnd pos && ((s.get pos).isAlphanum || s.get pos == '_' || s.get pos == '.') do pos := s.next pos
  unless pos != start && s.get (trivia s pos) == ';' do return none
  return some (s.extract start pos)

def headPosition (ts : Array Token) (start : Nat) :=
  if ts[start]!.text == "pub" then start+1 else start

def placeHead (ts : Array Token) (start : Nat) (scalarRecords places : Bool) : Bool := Id.run do
  let i := headPosition ts start
  let t := ts[i]!.text
  let after := ts[i+1]?.map (·.text) |>.getD ""
  if t == "proc" then return after != "("
  unless places do return false
  if t == "import" then return after.startsWith "\""
  if t == "impl" && after == "<" then return true
  if ["fn","extern","variant","type","private","mobile","policy","interface","impl","dynamic"].contains t then
    return Identifier.valid after
  if t == "record" || t == "resource" then
    let marker := ts[i+2]?.map (·.text) |>.getD ""
    if ["<","anchored","paired","derive","align","repr","allocator"].contains marker then return true
    if marker != "{" then return false
    if t == "resource" || !scalarRecords then return true
    for j in [i+3:ts.size] do
      let word := ts[j]!.text
      if word == "}" then break
      if word == "<" || (ts[j-1]!.text == ":" && Core.reservedTypeName word) then return true
  return false

/-- A value declaration and a place declaration can share one lexical
    module. Parentheses after `fn` still name an ordinary function called fn. -/
def placeDeclaration (ts : Array Token) (start : Nat) (scalarRecords := true) :=
  placeHead ts start scalarRecords true

/-- Only a declaration head can select the mixed lexer. The value loader
reads physical procedures. The graph loader also reads typed place declarations. -/
def hasPlaceHead (ts : Array Token) (places : Bool) : Bool :=
  walk 0 0 false
where
  walk (i depth : Nat) (head : Bool) : Bool :=
    if h : i + 1 < ts.size then
      if head && placeHead ts i true places then true
      else
        let t := ts[i].text
        let next := if t == "{" then depth+1 else if t == "}" then depth-1 else depth
        walk (i+1) next (next == 0 && (t == ";" || t == "}"))
    else false
  termination_by ts.size - i

def typedHeads (ts : Array Token) := hasPlaceHead ts true

def explicitModule (source : String) := (preambleName? source).isSome

def isModule (source : String) : Bool :=
  explicitModule source ||
    ((preambleName? source false).isSome && (lexFrame "" source 1).toOption.any typedHeads)

def moduleName (path source : String) : Except String String :=
  match preambleName? source <|> preambleName? source false with
  | some name => pure name
  | none => pure (((_root_.System.FilePath.mk path).fileStem).getD path)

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

/-- Braced data declarations enter the same nominal table, including its
    representation visibility, storage, disposal and mobility requirements. -/
private def nominal (file : Option String) (modifier : List String) : Parse Source.Declaration := do
  let kind ← Surface.take
  let name ← parseWord ["{","=","anchored","paired","align","repr","allocator","derive"]
  if kind.text == "type" then
    Surface.expect "="
    let target ← parseWord [";"]
    Surface.expect ";"
    return {header := declarationLine file kind ["type",name,"=",target]}
  let mut words := modifier ++ [kind.text,name]
  if ← Surface.accept "repr" then words := words ++ ["repr",(← Surface.take).text]
  if ← Surface.accept "align" then words := words ++ ["align",(← Surface.take).text]
  if ← Surface.accept "allocator" then
    Surface.expect "c"
    words := words ++ ["allocator","c",(← Surface.identifier).text,(← Surface.identifier).text]
  if ← Surface.accept "anchored" then
    if modifier.isEmpty then
      words := (if kind.text == "variant" then "sealed" else "private") :: words
    words := words ++ ["anchored",← parseWord ["via","derive","{"]]
    if ← Surface.accept "via" then words := words ++ ["via",(← Surface.take).text]
  else if ← Surface.accept "paired" then
    words := words ++ ["paired",(← Surface.take).text,(← Surface.take).text]
  let mut derives := #[]
  if ← Surface.accept "derive" then
    derives := #["derive"]
    while (← Surface.peek).text != "{" do
      derives := derives.push (← Surface.identifier).text
      discard <| Surface.accept ","
  Surface.expect "{"
  let mut members := #[]
  if kind.text == "variant" then
    while !(← Surface.accept "}") do
      let tag ← Surface.take
      members := (members.push (if members.isEmpty then "=" else "|")).push tag.text
      if (← Surface.peek).text == "(" then
        let args ← parseArguments
        for (arg,i) in args.zipIdx do
          members := members.push (if arg.contains ':' then arg else s!"field{i}:{arg}")
      unless ← Surface.accept "," do
        Surface.expect "}"
        break
  else
    while !(← Surface.accept "}") do
      while ["read","order"].contains (← Surface.peek).text && (← Surface.peekAt 1).text != ":" do
        members := members.push (← Surface.take).text
      members := members.push (← parseWord [";","}"])
      Surface.expect ";"
  return {header := declarationLine file kind (words ++ members.toList ++ derives.toList)}

structure Body where
  tokens : Array Token
  logical : Option LogicalExits := none
  deriving Inhabited

/-- Keep located procedure tokens until the loader has bound the file's imports.
    Package admission may remove logical import declarations, so identify each
    body by its declaration site. -/
structure Pending where
  unit : Source.Module
  ordinary : Bool := false
  sourceModule : Option String := none
  bodies : Std.HashMap (Nat × Nat) Body := {}
  deriving Inhabited

def Pending.add (p : Pending) (d : Source.Declaration) (body : Option Body := none) : Pending :=
  let bodies := body.elim p.bodies fun b => p.bodies.insert (d.header.number,d.header.column) b
  {p with unit := {p.unit with declarations := p.unit.declarations.push d}, bodies}

private def logicalDeclaration (p : Pending) (modifier : List String) : Parse Pending := do
  let c ← get
  let t ← Surface.peek
  while !([";","{","<eof>"].contains (← Surface.peek).text) do discard Surface.take
  let tokens := (modifier.map t.toSite.token).toArray ++ c.tokens.extract c.pos (← get).pos
  let h ← liftM <| Logical.parseTokens c.path p.unit.file (tokens.push ((← Surface.peek).toSite.token "<eof>"))
  let d := h.declaration
  if d.words.head? == some "foreign" then
    Surface.expect ";"
    return p.add d
  let body ← if h.expression.isEmpty then bracedBody d.procedure.get!.name else do
    Surface.expect ";"
    liftM <| h.expressionBody c.path
  return p.add d (some ⟨body,← liftM (h.exits)⟩)

def readDeclaration (p : Pending) (ordinary : Bool) : Parse Pending := do
  let visibility ← if ← Surface.accept "pub" then pure "pub"
    else if ← Surface.accept "private" then pure "private"
    else if ← Surface.accept "policy" then pure "policy"
    else pure (if ordinary then "private" else "")
  let mobile ← Surface.accept "mobile"
  let op := (← Surface.peek).text
  let prefix_ := if ["private","policy"].contains visibility && op != "resource" then [visibility] else []
  let modifier := prefix_ ++ if mobile then ["mobile"] else []
  let file := p.unit.file
  if Interface.keywords.contains op then
    let ds ← Interface.parse file (visibility == "private")
    return ds.foldl (fun st d => st.add d) p
  if op == "fn" then return ← logicalDeclaration p modifier
  if op == "extern" then return ← logicalDeclaration p (if visibility == "pub" then ["pub"] else [])
  if op == "proc" then
    let d ← Frame.parseDeclaration (← get).path file
    let header := {d.header with content := modifier ++ d.header.words}
    return p.add {header,procedure := some d.procedure} (some {tokens := d.body})
  if ["record","resource","variant","type"].contains op && (← Surface.peekAt 1).text != "(" then
    return p.add (← nominal file modifier)
  let mut d ← dataDeclaration file (if ["import","bind"].contains op then [] else modifier)
  if d.words.head? == some "foreign" then
    let binding ← liftM d.foreignBinding
    d := {d with procedure := some binding.procedure}
  return p.add d

def readModule (path source : String) (file : Option String := none) : Except String (String × Pending) := do
  let run : Parse (String × Pending) := do
    let frame ← Surface.accept "frame"
    Surface.expect "module"
    let name ← Surface.reference
    Surface.expect ";"
    let mut p : Pending := {unit := {file}, ordinary := !frame}
    while (← Surface.peek).text != "<eof>" do
      p ← readDeclaration p (!frame)
    return (name.text,p)
  return (← Pass.finish run {path,tokens := ← lexFrame path source 1}).1

end Vive.Surface.Frame
