-- SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
import Vive.Source.Rows.Indented
import Vive.Surface.Frame.Logical.Rows

namespace Vive.Source.Rows
open Surface

private def advance (s : Substring) (pos : Nat × Nat) :=
  s.foldl (fun (line,col) c => if c == '\n' then (line+1,1) else (line,col+1)) pos

/-- The raw reader keeps nested type arguments and their whitespace in
    one word. Recover each site before binding its constituents. -/
@[specialize] def foldWords [Monad m] (row : Row) (words : List String) (grouped : Bool)
    (initial : α) (step : α → Nat → Nat → Nat → String → m α) : m α := do
  let mut rest := row.slice
  let mut pos := (row.number,1)
  let mut out := initial
  let mut i := 0
  for word in words do
    let next := rest.trimLeft
    pos := if grouped then advance {rest with stopPos := next.startPos} pos
      else (pos.1,pos.2 + (next.startPos.byteIdx - rest.startPos.byteIdx))
    out ← step out i pos.1 pos.2 word
    pos := if grouped then advance word.toSubstring pos else (pos.1,pos.2+word.length)
    rest := next.drop word.length
    i := i+1
  return out

/-- Stop at the first exposed line break outside parentheses. The lexer
    consumes complete comments and quoted paths, including embedded punctuation. -/
def rowTokens (path source : String) (pos line column depth : Nat) (out : Array Token) :
    Except String (Array Token × Cursor) :=
  let site := Site.atPosition line column
  let done := fun stop => .ok (out.push (site.token "<eof>"),stop)
  if h : pos < source.utf8ByteSize then
    if depth == 0 && source.getUtf8Byte pos h == Lexer.ascii '\n' then done ⟨pos+1,line⟩
    else Lexer.scanStep source path pos line column h fun i l c spelling =>
      match spelling with
      | none => rowTokens path source i.val l c depth out
      | some word => rowTokens path source i.val l c (Frame.Logical.Rows.depthAfter word depth) (out.push (site.token word))
  else done (if column == 1 then ⟨pos,line-1⟩ else ⟨pos+1,line⟩)
termination_by source.utf8ByteSize - pos
decreasing_by all_goals have := i.property; omega

def tokens (path : String) (r : Row) :=
  rowTokens path r.slice.str r.slice.startPos.byteIdx r.number 1 0 #[]

/-- The keyword and name of a declaration belong to its first physical
    row. Its signature or inline body can open a parenthesized continuation. -/
def continued (path : String) (r : Row) (ts : Array Token) : Except String (Array Token) := do
  let depth := ts.foldl (fun n t => Frame.Logical.Rows.depthAfter t.text n) 0 (start := 2)
  if depth == 0 || r.after.byte ≥ r.slice.str.utf8ByteSize then return ts
  let (more,_) ← rowTokens path r.slice.str r.after.byte (r.number+1) 1 depth #[]
  return ts.pop ++ more

/-- Keep the gaps between located tokens, including line breaks.
    Omit comment text, including any punctuation inside it. -/
def render (first : Nat) (ts : Array Token) : String := Id.run do
  let mut text := ""
  let mut line := first
  let mut column := 1
  for t in ts do
    if t.line != line then
      text := text.pushn '\n' (t.line-line)
      line := t.line
      column := 1
    text := text.pushn ' ' (t.column-column) ++ t.text
    column := t.column + t.text.length
  return text

/-- The last token marks the end of the lexical interval. -/
def Row.withTokens (r : Row) (ts : Array Token) : Row :=
  ⟨r.number,(render r.number ts.pop).toSubstring⟩

def openRow (path : String) (r : Row) : Except String (Row × Cursor) := do
  let (ts,stop) ← tokens path r
  return (r.withTokens ts,stop)

def grouped (path : String) (r : Row) :=
  if nesting r.slice 0 == 0 then .ok (r,r.after) else openRow path r

end Vive.Source.Rows
