-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Surface.Lexer.Lines
import Vive.Source.Catalog
import Vive.Source.Headers.CoreBody
import Vive.Surface.Frame.Family.Directive
import Vive.Source.AssemblyText

/-! Capture slash comments as lexical intervals. Declaration and
    import readers see their original line and scalar coordinates. -/
namespace Vive.Source

/-- Distinguish a labelled implementation from a parenthesized body.
    Only the binder needs to tokenize the frame operands. -/
def implementationFrame? (rest : Substring) : Option (Substring × Substring) := do
  let name := rest.takeWhile fun c => c != '(' && !c.isWhitespace
  let tail := ({rest with startPos := name.stopPos} : Substring).trimLeft
  let args ← RowHead.dropPrefix? tail "in"
  guard (args.isEmpty || args.front.isWhitespace || args.front == '#')
  return (name,args)

/-- At the left margin, a physical instruction label can use any
    directive name. -/
def procedureRow (body : Bool) (row : Substring) : Bool :=
  if body then
    !codeEnd row.trimLeft
  else if let some rest := RowHead.after? row "implements" then
    (implementationFrame? rest).isSome
  else
    let head := Headers.Head.read row
    if head.fn then
      let tail := row.dropWhile (· != '=')
      !tail.isEmpty && (tail.drop 1).front != '>' &&
        (Surface.lex "" row.toString 1).toOption.any fun ts => (Headers.coreBody? ts).isSome
    else head.proc && !structuredSlots (lineTokens row)

namespace Comments
open Surface.Frame
open Surface.Lexer (CommentRange)

structure Region where
  template : List Substring := []
  heading : Bool := false
  instructions? : Option Nat := none
  depth : Nat := 0

/-- A template syntax parameter can spell a Surface branch keyword. -/
private def bindsInstructions (rows : List Substring) : Bool :=
  if rows.isEmpty then false else
  let text := String.intercalate "\n" (rows.reverse.map (·.toString))
  (Surface.lex "" text 1).toOption.any fun tokens =>
    tokens.zipIdx.any fun (t,i) => t.text == "instructions" &&
      tokens[i-1]?.any fun prev => ["(", ",", "syntax"].contains prev.text

structure Plan where
  region : Region
  scan : Bool

/-- GNU instruction bodies and pipe rows carry literal assembler text.
    All other rows use the same source comment syntax. -/
def plan (reg : Region) (r : Rows.Row) : Plan :=
  let inside := reg.instructions?.any (AssemblyText.inside r.slice)
  if reg.depth != 0 || inside && AssemblyText.usesSource r.slice then
    let depth := Rows.nesting r.slice reg.depth
    let template := if reg.heading then r.slice :: reg.template else reg.template
    ⟨{reg with depth,template,heading := reg.heading && depth != 0},true⟩
  else if inside then
    let left := r.slice.trimLeft
    let note := Surface.Lexer.opensNote left.str left.startPos.byteIdx &&
      (FamilyDirective.nextWord left.str left.stopPos.byteIdx left.startPos.byteIdx).toOption.join.all
        fun word => word == "expand" || word == "static"
    ⟨reg,note⟩
  else
  let source := r.slice.trimLeft.front != '|'
  let depth := if source then Rows.nesting r.slice 0 else 0
  let top := Rows.topLevel r.slice
  let starts := top && FamilyDirective.defines r.slice
  let template := if starts then [r.slice] else if top then [] else reg.template
  let literal := if AssemblyText.header r.slice && !bindsInstructions template then
      some (AssemblyText.width r.slice) else none
  ⟨⟨template,starts && depth != 0,literal,depth⟩,source⟩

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
  ranges : Array CommentRange := #[]
  error? : Option String := none

def step (s : State) (r : Rows.Row) : State :=
  if s.remaining > 0 then
    {s with remaining := s.remaining-1}
  else
    let p := plan s.region r
    if p.scan then
      let read := Surface.Lexer.lineInfo r.slice r.number
      let info := read.toOption.getD {}
      let error? := match read with | .error e => s.error? <|> some e | .ok _ => s.error?
      {s with region := following s.region r p info, remaining := info.count, ranges := s.ranges ++ info.ranges, error?}
    else {s with region := p.region}

/-- Replace slash comments with spaces before reading declarations.
    Source line numbers and Unicode scalar columns stay unchanged. -/
def State.render (s : State) (source : String) :=
  if s.ranges.isEmpty then source else
  let (i,text) := s.ranges.foldl (appendSpan source) (0,"")
  text ++ source.extract ⟨i⟩ source.endPos

/-- Inspect original margins before a module reader trims or expands them.
    A tab inside a comment, a quote or between tokens is not indentation. -/
private def margin (r : Rows.Row) (_ : Unit) : Except String (Unit × Rows.Extent) := do
  let first := r.slice.dropWhile (fun c => c == ' ' || c == '\r')
  if first.front == '\t' then
    let rest := first.trimLeft
    unless rest.isEmpty || rest.front == '#' do
      let column := first.startPos.byteIdx - r.slice.startPos.byteIdx + 1
      throw s!":{r.number}:{column}: S_SYNTAX: use spaces, not tabs, for indentation"
  return ((),{})

def inspect (source : String) : State :=
  let s : State := if Surface.Lexer.mayOpenNote source 0 source.utf8ByteSize then Rows.foldl source step {} {} else {}
  let indentation := fun _ : Unit =>
    if source.contains '\t' then
      match Rows.foldM (s.render source) margin {} () with
      | .ok _ => none
      | .error e => some e
    else none
  {s with error? := s.error? <|> indentation ()}

def read (path source : String) : Except String String :=
  let s := inspect source
  match s.error? with
  | some reason => .error (path ++ reason)
  | none => .ok (s.render source)

def templateRows (source : String) :=
  Rows.fields ((inspect source).render source)

end Comments

namespace Rows

inductive Section where
  | declarations
  | catalog (literal : Bool) (depth : Nat)
  | procedure
  | assembly (clause : AssemblyText.Clause)
  | continued (depth : Nat) (header : List String)

/-- Retain a continued function header until its final row selects the
    body reader. Other operands need only their parenthesis depth. -/
private def Section.group (row : Substring) (depth : Nat) (header : List String := [])
    (next := nesting row depth) : Section :=
  if next != 0 then
    let keep := !header.isEmpty || depth == 0 && Bodies.functionHead row
    .continued next (if keep then row.toString :: header else [])
  else if !header.isEmpty && procedureRow false (String.intercalate "\n" (row.toString :: header).reverse).toSubstring then
    .procedure
  else .declarations

private def Section.start (row : Substring) : Section × Bool :=
  if !topLevel row then
    match AssemblyText.Scope.enter row with
    | .source depth => (Section.group row 0 [] depth,false)
    | .assembly clause => (.assembly clause,false)
  else if procedureRow false row then (.procedure,true)
  else
    let head := RowHead.bare row
    let modifier := RowHead.after? head "static"
    let kind := modifier.getD head
    if RowHead.firstByte kind == Surface.Lexer.ascii 'a' && AssemblyText.nativeHead kind then
      (.assembly ⟨0,nesting row 0⟩,true)
    else if (RowHead.after? kind "codes").isSome then (.catalog modifier.isNone 0,true)
    else if (RowHead.after? kind "table").isSome then (.catalog (!(modifier.isSome && tableProjection row)) 0,true)
    else (Section.group row 0,true)

/-- Classify one visible row and advance to the section containing the next.
    Code names, instruction labels and grouped operands can spell directives. -/
@[inline] def Section.advance (s : Section) (row : Substring) : Section × Bool :=
  match s with
  | .catalog literal depth =>
    if depth == 0 && topLevel row then Section.start row
    else (.catalog literal (nesting row depth),false)
  | .procedure => (if procedureRow true row then s else .declarations,false)
  | .assembly clause =>
    match clause.advance? row with
    | some next => (.assembly next,false)
    | none => Section.start row
  | .continued depth header => (Section.group row depth header,false)
  | .declarations => Section.start row

/-- Visit each visible header with its physical source interval. -/
@[inline] def foldHeaders (source : String) (step : α → HeaderRow → α) (init : α) : α :=
  let add := fun (r : HeaderRow) (s : Section × α) =>
    let (next,header) := s.1.advance r.slice
    ((next, if header then step s.2 r else s.2), ({} : Extent))
  (visit (m := Id) source add 0 0 (.declarations,init)).2

structure FragmentSites where
  literals : List Nat
  assembly : Std.HashSet Nat

def FragmentSites.mask (s : FragmentSites) : Std.HashSet Nat := .ofList s.literals

/-- Index which rows can invoke a fragment and which calls belong to assembly.
    Catalog members and continued operands can spell template keywords. -/
@[specialize] def fragmentSites (rows : Array α) (text : α → String) : FragmentSites := Id.run do
  let mut native : Std.HashSet Nat := {}
  let mut section_ := Section.declarations
  let mut inside := []
  for h : i in [:rows.size] do
    let row := (text rows[i]).toSubstring
    let (next,visible) := section_.advance row
    if (section_ matches .continued .. | .catalog _ (_+1) | .assembly ⟨_,_+1⟩) ||
        ((section_ matches .procedure) && (Bodies.isPlaceDeclaration row || Bodies.isSignatureDeclaration row)) ||
        ((section_ matches .catalog true _) && !visible) then
      inside := (i+1) :: inside
    else if (section_ matches .assembly _) && (AssemblyText.kind row matches .call) then
      native := native.insert (i+1)
    section_ := next
  return ⟨inside,native⟩

end Rows

def Comments.templateMask (rows : Array String) : Std.HashSet Nat :=
  (Rows.fragmentSites rows id).mask

end Vive.Source
