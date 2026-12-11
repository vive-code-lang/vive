-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Catalog
import Vive.Source.Braced
import Vive.Surface.Frame.Family.Directive
import Vive.Source.AssemblyText

/-! Prepasses inspecting declaration and import rows retain physical
    coordinates. A row beginning inside a multiline Surface comment
    is invisible to these passes, even at column zero. -/
namespace Vive.Source

/-- At the left margin, a physical instruction label can use any
    directive name. A braced Surface body replaces the instruction body. -/
def procedureRow (body : Bool) (row : Substring) : Bool :=
  if body then
    let s := row.trimLeft
    !(Braced.starts s || codeEnd s)
  else
    row.front == 'p' && [["proc"], ["private","proc"], ["policy","proc"]].any (RowHead.begins row)

namespace Comments
open Surface.Frame
open Surface.Lexer (BlockRange LineInfo)

inductive Region where
  | core
  | logical
  | braced (last : Nat)
  | family (table : Bool) (template_ : Option Rows.Row := none) (literal : Option Nat := none)

/-- A bare template parameter can spell a Surface branch keyword. -/
private def bindsInstructions (row : Rows.Row) : Bool :=
  (Surface.lexFrame "" row.slice.toString row.number).toOption.any fun tokens =>
    tokens.zipIdx.any fun (t,i) => t.text == "instructions" &&
      tokens[i-1]?.any fun prev => prev.text == "(" || prev.text == ","

def enter (row : Rows.Row) : Region :=
  if FamilyDirective.selection row.slice then .family true
  else if FamilyDirective.defines row.slice then .family false (some row)
  else if staticCodes row.slice || staticTable row.slice || FamilyDirective.applies row.slice then .family false
  else if Bodies.logicalHead row.slice || Surface.Frame.Interface.starts row.slice then .logical
  else if Braced.starts row.slice then
    match Braced.ending row "" true with
    | .ok (some (last,_)) => .braced last.number
    | _ => .core
  else .core

def Region.inside (row : Rows.Row) : Region → Bool
  | .core => false
  | .braced last => row.number < last
  | .logical => !Rows.topLevel row.slice
  | .family table .. => table || !Rows.topLevel row.slice

structure Plan where
  region : Region
  scan : Bool
  mask : Bool

def plan (reg : Region) (r : Rows.Row) : Plan :=
  let inside := reg.inside r
  let next := if inside then reg else enter r
  match next with
  | .family table head start =>
    if start.any (AssemblyText.inside r.slice) then ⟨next,false,true⟩
    else if !table && AssemblyText.header r.slice && !head.any bindsInstructions then
      ⟨.family false head (some (AssemblyText.width r.slice)),false,true⟩
    else ⟨.family table head,r.slice.trimLeft.front != '|',true⟩
  | _ =>
    let call := FamilyDirective.invokes r.slice
    ⟨next,inside || call || Surface.Lexer.startsNote r.slice,call⟩

def Region.table : Region → Bool
  | .family t .. => t
  | _ => false

def Region.after (reg : Region) (info : LineInfo) :=
  if reg.table && info.closesTable then .family false else reg

structure State where
  region : Region := .core
  remaining : Nat := 0
  hidden : Std.HashSet Nat := {}
  blocks : Array BlockRange := #[]

def step (s : State) (r : Rows.Row) : State :=
  if s.remaining > 0 then
    {s with remaining := s.remaining-1, hidden := s.hidden.insert r.number}
  else
    let p := plan s.region r
    if p.scan then
      let info := Surface.Lexer.lineInfo r.slice p.region.table
      let blocks := if p.mask then s.blocks ++ info.blocks else s.blocks
      {s with region := p.region.after info, remaining := info.count, blocks}
    else {s with region := p.region}

def inspect (source : String) : State :=
  if Surface.Lexer.mayOpenBlock source 0 source.utf8ByteSize then Rows.foldl source step {} {} else {}

/-- One-based line numbers beginning inside a multiline Surface comment. -/
def hidden (source : String) := (inspect source).hidden

def blank (c : Char) := if c == '\n' then c else ' '

def blanks (text : String) := text.foldl (fun acc c => acc.push (blank c)) ""

def appendSpan (source : String) (acc : Nat × String) (span : BlockRange) :=
  let raw := source.extract ⟨acc.1⟩ ⟨span.first⟩
  let part := source.extract ⟨span.first⟩ ⟨span.stop⟩
  (span.stop,acc.2 ++ raw ++ blanks part)

/-- Remove block-comment content before textual template substitution,
    preserving its line breaks and width in Unicode scalars. -/
def State.templateText (s : State) (source : String) :=
  if s.blocks.isEmpty then source else
  let (i,text) := s.blocks.foldl (appendSpan source) (0,"")
  text ++ source.extract ⟨i⟩ source.endPos

def templateRows (source : String) :=
  let input := inspect source
  (((input.templateText source).splitOn "\n").toArray,input.hidden)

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
