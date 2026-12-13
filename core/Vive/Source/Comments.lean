-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Catalog
import Vive.Source.Headers.CoreBody
import Vive.Surface.Frame.Family.Directive
import Vive.Source.AssemblyText

/-! Prepasses inspecting declaration and import rows retain physical
    coordinates. A row beginning inside a multiline comment
    is invisible to these passes, even at column zero. -/
namespace Vive.Source

/-- At the left margin, a physical instruction label can use any
    directive name. -/
def procedureRow (body : Bool) (row : Substring) : Bool :=
  if body then
    !codeEnd row.trimLeft
  else if Bodies.functionHead row then
    let tail := row.dropWhile (· != '=')
    !tail.isEmpty && (tail.drop 1).front != '>' &&
      (Surface.lex "" row.toString 1).toOption.any fun ts => (Headers.coreBody? ts).isSome
  else
    row.front == 'p' && procHeads.any (RowHead.begins row) && !structuredSlots (lineTokens row)

namespace Comments
open Surface.Frame
open Surface.Lexer (CommentRange)

structure Region where
  template? : Option Rows.Row := none
  instructions? : Option Nat := none

/-- A template syntax parameter can spell a Surface branch keyword. -/
private def bindsInstructions (row : Rows.Row) : Bool :=
  (Surface.lex "" row.slice.toString row.number).toOption.any fun tokens =>
    tokens.zipIdx.any fun (t,i) => t.text == "instructions" &&
      tokens[i-1]?.any fun prev => ["(", ",", "syntax"].contains prev.text

structure Plan where
  region : Region
  scan : Bool

/-- GNU instruction bodies and pipe rows carry literal assembler text.
    All other rows use the same source comment syntax. -/
def plan (reg : Region) (r : Rows.Row) : Plan :=
  if reg.instructions?.any (AssemblyText.inside r.slice) then ⟨reg,false⟩ else
  let head := if Rows.topLevel r.slice then
      if FamilyDirective.defines r.slice then some r else none
    else reg.template?
  let literal := if AssemblyText.header r.slice && !head.any bindsInstructions then
      some (AssemblyText.width r.slice) else none
  ⟨⟨head,literal⟩,r.slice.trimLeft.front != '|'⟩

def blank (c : Char) := if c == '\n' then c else ' '

def blanks (text : String) := text.foldl (fun acc c => acc.push (blank c)) ""

def appendSpan (source : String) (acc : Nat × String) (span : CommentRange) :=
  let raw := source.extract ⟨acc.1⟩ ⟨span.first⟩
  let part := source.extract ⟨span.first⟩ ⟨span.stop⟩
  (span.stop,acc.2 ++ raw ++ blanks part)

/-- A comment can precede an instruction header or split a template
    header. Classify the visible rows, including the row where the
    final comment closes, at their original scalar columns. -/
def following (reg : Region) (r : Rows.Row) (p : Plan) (info : Surface.Lexer.LineInfo) :=
  if info.ranges.isEmpty then p.region else if !info.visible then reg else
  let src := r.slice.str
  let (last,view) := info.ranges.foldl (appendSpan src) (r.slice.startPos.byteIdx,"")
  let stop := if info.count == 0 then r.slice.stopPos else ⟨lineEnd src last⟩
  let text := view ++ src.extract ⟨last⟩ stop
  Rows.foldl text (fun g row => (plan g row).region) ⟨0,r.number-1⟩ reg

structure State where
  region : Region := {}
  remaining : Nat := 0
  hidden : Std.HashSet Nat := {}
  ranges : Array CommentRange := #[]
  error? : Option String := none

def step (s : State) (r : Rows.Row) : State :=
  if s.remaining > 0 then
    {s with remaining := s.remaining-1, hidden := s.hidden.insert r.number}
  else
    let p := plan s.region r
    if p.scan then
      let read := Surface.Lexer.lineInfo r.slice r.number
      let info := read.toOption.getD {}
      let error? := match read with | .error e => s.error? <|> some e | .ok _ => s.error?
      {s with region := following s.region r p info, remaining := info.count, ranges := s.ranges ++ info.ranges, error?}
    else {s with region := p.region}

def inspect (source : String) : State :=
  if Surface.Lexer.mayOpenNote source 0 source.utf8ByteSize then Rows.foldl source step {} {} else {}

/-- One-based line numbers beginning inside a multiline comment. -/
def hidden (source : String) := (inspect source).hidden

/-- Replace slash comments with spaces before reading declarations.
    Source line numbers and Unicode scalar columns stay unchanged. -/
def State.render (s : State) (source : String) :=
  if s.ranges.isEmpty then source else
  let (i,text) := s.ranges.foldl (appendSpan source) (0,"")
  text ++ source.extract ⟨i⟩ source.endPos

def read (path source : String) : Except String String :=
  let s := inspect source
  match s.error? with
  | some reason => .error (path ++ reason)
  | none => .ok (s.render source)

def templateRows (source : String) :=
  let input := inspect source
  (((input.render source).splitOn "\n").toArray,input.hidden)

def templateMask (input : Array String × Std.HashSet Nat) :=
  input.2.insertMany (Catalog.literalRows input.1 id input.2)

end Comments

namespace Rows

@[inline] def visibleStep (hidden : Std.HashSet Nat) (step : α → Row → α)
    (state : Option Catalog × α) (row : Row) : Option Catalog × α :=
  if hidden.contains row.number then state
  else match Catalog.position state.1 row.slice with
    | .member => state
    | .terminator => (none,state.2)
    | .outside => (catalogAt? row.slice, step state.2 row)

/-- Discover directives in source order, excluding multiline comment
    continuations and the bodies of explicit and indented code families. -/
@[inline] def foldVisible (source : String) (step : α → Row → α) (init : α) : α :=
  (foldl source (visibleStep (Comments.hidden source) step) {} (none,init)).2

inductive Section where
  | declarations
  | codes
  | procedure
  deriving BEq

/-- Classify one visible row and advance to the section containing the next.
    At the left margin, code names and procedure labels can spell directives. -/
@[inline] def Section.advance (s : Section) (row : Substring) : Section × Bool :=
  match s with
  | .codes => (if codeEnd row then .declarations else s,false)
  | .procedure => (if procedureRow true row then s else .declarations,false)
  | .declarations =>
    if !topLevel row then (s,false)
    else if procedureRow false row then (.procedure,true)
    else if codeGroup row then (.codes,true)
    else (s,true)

@[inline] def foldHeaders (source : String) (hidden : Std.HashSet Nat) (step : α → Row → α) (init : α) :=
  let visit := fun (state : Section × α) (row : Row) =>
    if hidden.contains row.number then state else
    let (next,header) := state.1.advance row.slice
    (next, if header then step state.2 row else state.2)
  (foldl source visit {} (.declarations,init)).2

end Rows

end Vive.Source
