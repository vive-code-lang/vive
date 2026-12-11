-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import Vive.Source.Braced
import Vive.Source.HeaderKinds
import Vive.Surface.Frame.Family.Directive
import Vive.Source.AssemblyText

/-! Prepasses inspecting declaration and import rows retain physical
    coordinates. A row beginning inside a multiline Surface comment
    is invisible to these passes, even at column zero. -/
namespace Vive.Source

def staticTable (row : Substring) := RowHead.begins row ["static","table"]

def staticCodes (row : Substring) := RowHead.begins row ["static","codes"]

/-- A generated token table selects and substitutes rows before the
    ordinary literal-table reader captures its published cells. -/
def generatedTable (row : Substring) :=
  staticTable row && (lineTokens row).getLast? == some "="

def projectedCollection (row : Substring) := staticCodes row || generatedTable row

/-- An unindented closing marker. Most rows are data or instructions
    and need no tokenization to rule out the marker. -/
@[inline] def codeEnd (row : Substring) := row.front == 'e' && lineTokens row == ["end"]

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

end Comments

/-- Split options from an inline vocabulary or an indented schema.
    A lookup's own name and key column may themselves be named `columns`. -/
private def optionCount (words : List String) : Nat :=
  let c := match words.drop 2 with
    | "c" :: symbol :: _ => if symbol.startsWith "VIVE_CODES_" then 4 else 3
    | _ => 2
  match words.drop c with
    | "lookup" :: _ :: "by" :: _ :: _ => c+4
    | "lookup" :: _ :: _ => c+2
    | _ => c

def codeParts (words : List String) : List String × List String :=
  let n := optionCount words
  let tail := words.drop n
  if tail.head? == some "columns" then (words.take n,tail)
  else words.span (· != "=")

inductive Catalog where
  | block
  | row (options : List String) (first : String) (rest : List String)
  | layout (options schema : List String)

def catalog (words : List String) : Catalog :=
  match codeParts words with
  | (opts, ["="]) => .layout opts []
  | (opts, "=" :: first :: rest) => .row opts first rest
  | (opts, fields@("columns" :: _ :: _)) => .layout opts fields
  | _ => .block

def Catalog.isInline : Catalog → Bool
  | .row .. => true
  | _ => false

def Catalog.schema? : Catalog → Option (List String)
  | .layout _ fields => some fields
  | _ => none

def codeGroup (row : Substring) : Bool := Id.run do
  if staticCodes row then return (catalog (lineTokens row).tail!).schema?.isNone
  return RowHead.begins row ["codes"] && (catalog (lineTokens row) matches .block)

@[inline] def codeBoundary (layout : Bool) (row : Substring) :=
  if layout then Rows.topLevel row else codeEnd row

/-- At the left margin, a member of a code family may look like an import. -/
@[inline] def codeRegion (inside : Bool) (row : Substring) (masked := false) : Bool :=
  if inside then !codeEnd row else codeGroup row && !masked

@[inline] def Rows.visibleStep (hidden : Std.HashSet Nat) (step : α → Row → α)
    (state : Bool × α) (row : Row) : Bool × α :=
  let (codes,acc) := state
  let masked := hidden.contains row.number
  (codeRegion codes row.slice masked, if codes || masked then acc else step acc row)

/-- Discover directives in source order. Multiline comment continuations
    and code-family members through their closing `end` are invisible. -/
@[inline] def Rows.foldVisible (source : String) (step : α → Row → α) (init : α) : α :=
  (foldl source (visibleStep (Comments.hidden source) step) {} (false,init)).2

namespace Rows

inductive Section where
  | declarations
  | codes
  | procedure

/-- Classify one visible row and advance to the section containing the next.
    At the left margin, code names and procedure labels can spell directives. -/
def Section.advance (s : Section) (row : Substring) (masked := false) : Section × Bool :=
  if masked then (s,false) else match s with
  | .codes => (if codeEnd row then .declarations else s,false)
  | .procedure => (if procedureRow true row then s else .declarations,false)
  | .declarations =>
    if !topLevel row then (s,false)
    else if procedureRow false row then (.procedure,true)
    else if codeGroup row then (.codes,true)
    else (s,true)

@[inline] def foldHeaders (source : String) (hidden : Std.HashSet Nat) (step : α → Row → α) (init : α) :=
  let visit := fun (state : Section × α) (row : Row) =>
    let (next,header) := state.1.advance row.slice (hidden.contains row.number)
    (next, if header then step state.2 row else state.2)
  (foldl source visit {} (.declarations,init)).2

end Rows

private def startsWord (row : Substring) (word : String) : Bool :=
  (row.dropPrefix? word.toSubstring).any (fun rest => rest.isEmpty || rest.front.isWhitespace)

def publicImport (row : Substring) : Bool :=
  (RowHead.after? row "pub").any fun tail => startsWord tail "import" || startsWord tail "imports"

def fileGroupDirective (row : Substring) : Bool :=
  startsWord row "imports" || publicImport row

end Vive.Source
